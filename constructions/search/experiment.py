"""Optional numerical search, separate from the exact verifier.

Run from a scratch directory. Supply a locally saved Packing Arena source
record and a compiled search program. Only decimal unit-size input is
supported. No files in the repository are overwritten.
"""
import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program", type=Path)
    ap.add_argument("record", type=Path)
    ap.add_argument("target", type=int)
    ap.add_argument("destination", type=Path)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--attempts", type=int, default=22)
    args=ap.parse_args()
    if args.destination.exists():
        ap.error("Choose an unused destination file")
    verifier=Path(__file__).resolve().parent.parent/"verify.py"
    subprocess.run([sys.executable, "-IB", str(verifier), str(args.record)], check=True)
    data=json.loads(args.record.read_bytes())
    best=data["best"]
    c=best["certificate"]
    src=data["case"]["n"]
    n=args.target
    if not (7<=n<=1024 and 7<=src<=1000 and c.get("unit","1")=="1"):
        ap.error("Unsupported input size or unit")
    sources=best["sources"]+best["found"].get("sources",[])
    origin=next(s for s in sources if s.get("name")=="Packing Arena" and s.get("license")=="CC BY 4.0")
    name=best["found"]["name"]
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as temp:
        root=Path(temp)
        (root/"seeds").mkdir()
        out=root/"out"
        out.mkdir()
        with (root/"seeds"/f"{src}.txt").open("w",encoding="ascii") as f:
            print(c["side"],file=f)
            for p in c['placements']:
                a=2*math.atan(float(p["turn"]))+math.pi*p.get("quarter",0)/2
                print(p['x'],p['y'],a+math.pi/3,file=f)
        subprocess.run([str(args.program.resolve()),str(n),str(src),str(args.attempts),str(args.seed)],cwd=root,check=True)
        files=list(out.glob("*.txt"))
        if not files:
            raise SystemExit("No improved reduced placement was saved.")
        lines=files[0].read_text(encoding="ascii").splitlines()
    _,pen,wall,r=map(float,lines[0].split())
    # Safety margins for exporting decimals. The exact checker is decisive.
    scale=1+2*pen+2e-12
    side=f'{math.ceil(((wall+r)*scale+2e-11)*1e11)/1e11:.11f}'
    poses=[]
    for line in lines[1:]:
        x,y,a=map(float,line.split())
        angle=math.remainder(a-math.pi/3,2*math.pi)
        k=round(angle/(math.pi/2))
        turn=math.tan((angle-k*math.pi/2)/2)
        poses.append(dict(x=f"{x*scale:.14f}",y=f"{y*scale:.14f}",turn=f"{turn:.15f}",quarter=k%4))
    result={"format":"packing-arena-submission-1","case":{"piece":"triangle","container":"circle","n":n},
            "certificate":{"field":"Q(sqrt3)","side":side,"placements":poses},
            "comment":f"Adapted by numerical search from {name}, Packing Arena {origin['id']}, n={src}, CC BY 4.0."}
    text=json.dumps(result,ensure_ascii=False,indent=2)+"\n"
    subprocess.run([sys.executable,"-IB",str(verifier),"-"],input=text.encode("utf8"),check=True)
    with args.destination.open("x",encoding="utf8") as f:
        f.write(text)


if __name__=="__main__":
    main()
