import TrianglePacking.ThreeModel

/-!
# A separating side between a central and exterior triangle

The first three alternatives use a side of the central triangle. The last
one uses the principal side of the exterior triangle.
-/

namespace TrianglePacking.FourLocal
open Real

def CentralCut (i : ThreeLower.Core) (e : ThreeLower.Pose) : Prop :=
  e.Below (cos (0 - e.u)) (sin (0 - e.u)) (-i.a) ∨
  e.Below (cos (2 * π / 3 - e.u)) (sin (2 * π / 3 - e.u)) (-i.b) ∨
  e.Below (cos (-(2 * π / 3) - e.u)) (sin (-(2 * π / 3) - e.u)) (-i.c) ∨
  ThreeLower.Sector i.a i.b i.c e.u e.x

end TrianglePacking.FourLocal
