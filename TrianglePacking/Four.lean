import TrianglePacking.UpperFour
import TrianglePacking.FourModel
import TrianglePacking.FourSharp

/-! Sharpness of the projection relaxation. See TrianglePacking.OptimalFour
for the theorem about all Cartesian packings. -/
namespace TrianglePacking

theorem FourLocal.sharpFourRelaxed : IsLeast {r : ℝ | FourLocal.Relaxed r} R₄ :=
  ⟨⟨FourLocal.sharpRing.1.1, Or.inr (Or.inl FourLocal.achieved)⟩,
    fun _ h => FourLocal.lowerFourRelaxed h⟩

end TrianglePacking
