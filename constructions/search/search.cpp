// Search for upper bounds only. Check exported placements separately by exact arithmetic.
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using vec=vector<double>;
const double U=1/sqrt(3.), H=sqrt(.75), PI=acos(-1.), tau=2*PI;
struct V {
  double x,y;
  V operator+(V q)const{return {x+q.x,y+q.y};}
  V operator-(V q)const{return {x-q.x,y-q.y};}
  V operator*(double t)const{return {x*t,y*t};}
  double dot(V q)const{return x*q.x+y*q.y;}
  double sq()const{return dot(*this);}
  double det(V q)const{return x*q.y-y*q.x;}
  V turn()const{return {-.5*x-H*y,H*x-.5*y};}
};
V polar(double a){return {cos(a),sin(a)};}
struct Pose{V c,v[3];};
struct Solver{
  int n;
  vector<Pose> p;
  vector<vector<int>> nb;
  vec last;
  void refresh(const vec& x){
    bool redo=last.empty();
    for(int i=0;!redo && i<n;i++){
      double dx=x[3*i]-last[3*i],dy=x[3*i+1]-last[3*i+1];
      if(dx*dx+dy*dy>.0081)redo=true;
    }
    if(!redo)return;
    last=x;nb.resize(n);
    for(int i=0;i<n;i++){
      nb[i].clear();
      for(int j=0;j<i;j++){
        double dx=x[3*i]-x[3*j],dy=x[3*i+1]-x[3*j+1];
        if(dx*dx+dy*dy<1.8)nb[i].push_back(j);
      }
    }
  }
  double pen,wall,mu,eps;
  Solver(int n):n(n),p(n){}
  double f(const vec &a,vec &z){
    refresh(a);double R=a.back(),value=0;
    pen=wall=0;fill(z.begin(),z.end(),0.);
    for(int i=0;i<n;i++){
      auto &A=p[i];
      A.c={a[3*i],a[3*i+1]};A.v[0]=polar(a[3*i+2]);A.v[1]=A.v[0].turn();A.v[2]=A.v[1].turn();
      for(auto u:A.v){
        V w=A.c-u*U;double d=sqrt(w.sq());
        if(d<=R)continue;
        double e=d-R,dw=e/d;value+=e*e;
        wall=max(wall,e);z.back()-=e;
        z[3*i]+=dw*w.x;z[3*i+1]+=dw*w.y;z[3*i+2]-=U*dw*u.det(w);
      }
      for(int j:nb[i]){
        auto &B=p[j];V d=A.c-B.c;
        if(d.sq()>=1.333333334)continue;
        int k1=0,k2=0;
        double t1=A.v[0].dot(d),t2=-B.v[0].dot(d);
        for(int k=1;k<3;k++){
          double x=A.v[k].dot(d),y=-B.v[k].dot(d);
          if(x<t1)t1=x,k1=k;
          if(y<t2)t2=y,k2=k;
        }
        if(min(t1,t2)<-H-eps)continue;
        // Maximum inner product over rotations by 120 degrees
        V a0=A.v[0]; int k=0;
        double x=a0.dot(B.v[0]),y=a0.dot(B.v[1]),l=a0.dot(B.v[2]);
        if(y>x)swap(x,y),k=1;
        if(l>x)y=x,x=l,k=2;else y=max(y,l);
        double s=a0.det(B.v[k]);
        double bias=0;
        if(x-y<eps && eps>0){
          double u=(x-y)/eps;
          bias=.25*eps*(1-u)*(1-u);
          s=.5*((1+u)*s+(1-u)*copysign(sqrt(max(0.,1-y*y)),-s));
        }
        double e=min(t1,t2)+U*(.5+x+bias);
        if(e<=0)continue;
        pen=max(pen,e);value+=e*e;
        V dir=t1<t2?A.v[k1]:B.v[k2]*(-1);
        z[3*i]+=e*dir.x;z[3*i+1]+=e*dir.y;
        z[3*j]-=e*dir.x;z[3*j+1]-=e*dir.y;
        z[3*i+2]+=e*U*s; z[3*j+2]-=e*U*s;
        z[3*(t1<t2?i:j)+2]+=e*dir.det(d);
      }
    }
    z.back()+=mu;
    return .5*value+mu*R;
  }
  double dot(const vec &a,const vec &b){return inner_product(a.begin(),a.end(),b.begin(),0.);}
  void ax(vec& a,double t,const vec& b){for(int i=0;i<(int)a.size();i++) a[i]+=t*b[i];}
  void lbfgs(vec &x,double m,double sm,int it){
    mu=m;eps=sm;int L=x.size();const int M=14;
    vector<vec> S(M,vec(L)),Y=S;
    double ro[M],al[M];vec d(L),g(L),h(L),q(L);
    double old=f(x,g),scale=.25;
    int step=0;
    for(int j=0;j<it;j++){
      if(dot(g,g)<m*m*1e-9)break;
      d=g;int start=max(0,step-M);
      for(int a=step-1;a>=start;a--){int k=a%M;al[k]=ro[k]*dot(S[k],d);ax(d,-al[k],Y[k]);}
      for(auto &v:d)v*=scale;
      for(int a=start;a<step;a++){int k=a%M;ax(d,al[k]-ro[k]*dot(Y[k],d),S[k]);}
      double t=1.,sl=dot(d,g),now;
      for(;;){
        q=x;ax(q,-t,d);now=f(q,h);
        if(now<=old-.0001*t*sl)break;
        t*=.5;if(t<1e-13)return;
      }
      int k=step%M;
      double sy=0,yy=0;
      for(int i=0;i<L;i++){S[k][i]=q[i]-x[i];Y[k][i]=h[i]-g[i];sy+=S[k][i]*Y[k][i];yy+=Y[k][i]*Y[k][i];}
      if(sy>1e-30){ro[k]=1/sy;scale=sy/yy;step++;}else {step=0;scale=.05;}
      swap(q,x);swap(g,h);old=now;
    }
  }
  double score(const vec& x){mu=eps=0;vec g(x.size());f(x,g);return x.back()+wall+(x.back()+wall)*pen/max(.05,U-pen);}
  void relax(vec &x, int stage){
    if(stage==0){
      lbfgs(x,.7,.06,160);lbfgs(x,.15,.013,140);lbfgs(x,.018,.001,160);
    }
    if(stage==1){
      lbfgs(x,.003,.0002,260);lbfgs(x,.00015,.00001,360);
    }
    if(stage==2){
      lbfgs(x,2e-5,2e-6,600);lbfgs(x,5e-7,1e-7,800);
      lbfgs(x,1e-8,1e-9,900);lbfgs(x,1e-10,1e-11,1100);
    }
  }
};
void save(string fn,const vec& x, Solver &sol){
    ofstream f(fn);f<<setprecision(17)<<sol.score(x)<<" "<<sol.pen<<" "<<sol.wall<<" "<<x.back()<<"\n";
    for(int i=0;i<sol.n;i++)f<<x[3*i]<<" "<<x[3*i+1]<<" "<<x[3*i+2]<<"\n";
}
vec readvec(int n){
  ifstream f("seeds/"+to_string(n)+".txt");vec x(3*n+1);f>>x.back();for(int i=0;i<3*n;i++)f>>x[i];if(!f)throw runtime_error("Missing or invalid seed");return x;
}
void work(int n,int attempts,int seed){
    Solver sol(n);vec orig=readvec(n),best=orig;string base="out/"+to_string(n)+"-"+to_string(seed);
    double r0=orig.back(),limit=r0;mt19937 gen(seed*1403+n);
    uniform_real_distribution<double> rand(-1,1);
    ostringstream log;
    log<<setprecision(13)<<n<<" start "<<sol.score(orig);
    for(int u=0;u<attempts;u++){
      vec x=best;
      if(u>0){
        int i=gen()%n;
        if(u%3==1){for(int a=0;a<15;a++){int j=gen()%n;if(hypot(x[3*j],x[3*j+1])>hypot(x[3*i],x[3*i+1]))i=j;}}
        double rad=.4+1.*abs(rand(gen)),amp=.05+.35*abs(rand(gen));
        for(int j=0;j<n;j++){
          double d=hypot(x[3*i]-x[3*j],x[3*i+1]-x[3*j+1]);
          if(d<rad){
            x[3*j]+=rand(gen)*amp;x[3*j+1]+=rand(gen)*amp;
            x[3*j+2]+=rand(gen)*amp*3;
          }
        }
        sol.lbfgs(x,.045,.003,180);
        sol.lbfgs(x,.006,.0003,260);
      }
      sol.lbfgs(x,.0008,.00004,480);
      sol.lbfgs(x,.00005,.000004,650);
      double mid=sol.score(x);
      if(u==0||mid<limit+.0004){
        sol.relax(x,2);double r=sol.score(x);
        if(u==0||r<limit){
          log<<" #"<<u<<" "<<r;save(base+".txt",x,sol);
          limit=r;best=x;
        }
      }
      if(u==0||u%10==9){ofstream out(base+".log");out<<log.str()<<" step "<<u<<" diff "<<setprecision(9)<<limit-r0<<endl;}
    }
    cout<<log.str()<<" final diff "<<limit-r0<<endl;
}

void reduce_n(int n,int src,int reps){
  vec base=readvec(src);
  Solver sol(n);mt19937 gen(src+31*n);double best=base.back();
  for(int k=0;k<reps;k++){
    vector<pair<double,int>> ids;
    for(int j=0;j<src;j++){
      double len=hypot(base[3*j],base[3*j+1]);
      double u=gen()*1./gen.max();
      ids.emplace_back(len+.55*u,j);
    }
    sort(ids.rbegin(),ids.rend());
    vector<int> mask(src);for(int j=0;j<src-n;++j)mask[ids[(j+k*3)%int(min(src-n+38,src))].second]=1;
    vec x;
    for(int j=0;j<src;j++)if(!mask[j])x.insert(x.end(),base.begin()+3*j,base.begin()+3*j+3);
    x.push_back(base.back());
    sol.lbfgs(x,.15,.005,220);
    sol.lbfgs(x,.02,.001,380);
    sol.lbfgs(x,.001,.00009,550);
    sol.lbfgs(x,.0001,.00001,600);
    if(sol.score(x)<best+.0012){
      sol.relax(x,2);
      double r=sol.score(x);
      if(r<best){
        best=r;
        save("out/"+to_string(n)+"-from-"+to_string(src)+"-d.txt",x,sol);
        cout<<n<<" <- "<<src<<" #"<<k<<"  "<<setprecision(13)<<r<<" "<<best-base.back()<<endl;
      }
    }
  }
}

void extend_n(int n){
  int src=1000;vec base=readvec(src);
  Solver sol(n);mt19937 gen(n);double best=1e3,R=base.back();
  for(int k=0;k<4;k++){
    vec x(base.begin(),base.end()-1);
    double offset=(gen()*1./gen.max())*tau;
    for(int i=0;i<n-src;i++){
      double g=offset+tau*i/(n-src);
      V pt=polar(g)*(R+.25);
      x.insert(x.end(),{pt.x,pt.y,g});
    }
    x.push_back(R+.01);
    sol.lbfgs(x,.22,.012,480);
    sol.lbfgs(x,.055,.002,620);
    sol.lbfgs(x,.005,.0004,800);
    sol.lbfgs(x,.0003,.00002,900);
    if(sol.score(x)<best+.002){
      sol.relax(x,2);
      double r=sol.score(x);
      if(r<best){
        best=r;save("out/"+to_string(n)+"-from-1000-e.txt",x,sol);
        cout<<n<<" #"<<k<<" "<<setprecision(14)<<r<<endl;
      }
    }
  }
}

int main(int argc,char **argv){
    if(argc!=5){
      cerr<<"Usage: search TARGET SOURCE TRIALS SEED\n";
      return 2;
    }
    try{
        int n=stoi(argv[1]),source=stoi(argv[2]),trials=stoi(argv[3]),seed=stoi(argv[4]);
        if(n<7 || n>1024 || source<7 || source>1000 || trials<1 || trials>1000 ||
           seed<1 || seed>10000)throw invalid_argument("Out of range");
        if(n==source) work(n,trials,seed);
        else if(n<source) reduce_n(n,source,trials);
        else if(source==1000) extend_n(n);
        else throw invalid_argument("Extension expects the 1000-piece starting point");
    }catch(const exception &e){cerr<<e.what()<<"\n";return 1;}
}
