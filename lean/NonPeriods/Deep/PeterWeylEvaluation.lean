-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.PeterWeylCost

@[expose] public section
noncomputable section
namespace NonPeriods.CoordH


variable {r : ℕ} {d : Fin r → ℕ} {k : Subfield ℂ} {A : Fin r → Mat2 ℂ}

open scoped Classical

/-- Read the support of the Peter–Weyl expansion at a generic point.
Extend the support by the empty set off the range of evaluation. -/
def evaluatedSupport (h : ∀ i, (A i).det = tPi ^ d i)
    (ds : DirectSum.IsInternal (coefficientSpace k d)) (z : ℂ) : Finset (PWWeight r) :=
  if hz : ∃ x, periodEval k d A h x = z then
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (coefficientSpace k d)) ds).symm
      hz.choose).support
  else ∅

theorem support_rule (h : ∀ i, (A i).det = tPi ^ d i)
    (generic : Function.Injective (periodEval k d A h))
    (ds : DirectSum.IsInternal (coefficientSpace k d)) :
    PeterWeylRule k d A (evaluatedSupport h ds) := by
  refine ⟨ds, ?_⟩
  intro ev hs hm x w
  have he : ev = periodEval k d A h := block_ext (hs.trans evalAt_s.symm)
    fun i p q => (hm i p q).trans (periodEval_block h i p q).symm
  subst ev
  have hx : ∃ y, periodEval k d A h y = periodEval k d A h x := ⟨x, rfl⟩
  rw [evaluatedSupport, dite_eq_left hx, generic hx.choose_spec]
  exact DFinsupp.mem_support_iff

theorem evaluatedSupport_smul (h : ∀ i, (A i).det = tPi ^ d i)
    (generic : Function.Injective (periodEval k d A h))
    (ds : DirectSum.IsInternal (coefficientSpace k d))
    {z : ℂ} {c : k} (hc : c ≠ 0) :
    evaluatedSupport h ds ((c : ℂ) * z) = evaluatedSupport h ds z := by
  by_cases hz : ∃ x, periodEval k d A h x = z
  · obtain ⟨x, rfl⟩ := hz
    have pw := support_rule h generic ds
    have he : (c : ℂ) * periodEval k d A h x = periodEval k d A h (c • x) :=
      (map_smul (periodEval k d A h) c x).symm
    ext w
    rw [he, pw.support (periodEval k d A h) evalAt_s (periodEval_block h),
      pw.support (periodEval k d A h) evalAt_s (periodEval_block h), map_smul]
    simp [DirectSum.smul_apply, hc]
  · have hn : ¬ ∃ x, periodEval k d A h x = (c : ℂ) * z := by
      rintro ⟨x,hx⟩
      apply hz
      refine ⟨c⁻¹ • x, ?_⟩
      rw [map_smul, hx]
      exact inv_smul_smul₀ hc z
    rw [evaluatedSupport, dite_eq_right hn, evaluatedSupport, dite_eq_right hz]

end NonPeriods.CoordH
