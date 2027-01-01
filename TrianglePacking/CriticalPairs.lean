import TrianglePacking.CriticalArrow

/-!
# Pairwise bounds at the minimum radius

Short arcs include the endpoint 120°. The last field keeps a quantitative
bound up to 180° for the two outward-pointing arrows.
-/
noncomputable section
namespace TrianglePacking.FourLocal.Rigid
open Real
open TrianglePacking.Cycle (Normal Long Test)

variable {v w : Normal} {g : ℝ} {s : Bool}

private theorem near (hv : OnDisk v) (hw : OnDisk w) (lg : 0 ≤ g)
    (rg : g ≤ 120) (hyp : Alternative s v w g) : 48 < g ∧ Arrow s v w g := by
  rcases reduce hv hw lg (by linarith) hyp with p | p
  · exact by_principal hv hw lg rg p
  · exact by_secondary hv hw lg rg p

/-- The full six-axis projection test implies all closed-disk pair rules,
including the equality cases at the two critical head depths. -/
theorem FullArc.pair (h : FullArc v w g) (hv : OnDisk v) (hw : OnDisk w) :
    Pair v w g := by
  have close : g ≤ 120 → 48 < g ∧ (Arrow true v w g ∨ Arrow false w v g) := by
    intro sm
    rcases h.2 (by linarith) with a | a
    · have hit := near hv hw h.1 sm a
      exact ⟨hit.1, Or.inl hit.2⟩
    · have hit := near hw hv h.1 sm a
      exact ⟨hit.1, Or.inr hit.2⟩
  refine ⟨?_, fun sm => (close sm).2, ?_, ?_⟩
  · rcases le_or_gt g 120 with sm | big
    · exact (close sm).1
    · linarith
  · intro lg rg
    rcases h.2 (by linarith) with a | a
    · exact Or.inr (large_test hv lg rg (large_endpoint hv hw lg (by linarith) a))
    · exact Or.inl (large_test hw lg rg (large_endpoint hw hv lg (by linarith) a))
  · intro lg rg lv lw
    rcases h.2 rg with a | a
    · have lim := opposite_bound lg rg (large_endpoint hv hw lg rg a) lv
      simpa only [add_comm] using lim
    · exact opposite_bound lg rg (large_endpoint hw hv lg rg a) lw

end TrianglePacking.FourLocal.Rigid
