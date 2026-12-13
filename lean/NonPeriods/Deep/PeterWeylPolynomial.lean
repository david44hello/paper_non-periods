-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.PeterWeylSupport

@[expose] public section
noncomputable section
namespace NonPeriods.CoordH


variable {r : ℕ} {d : Fin r → ℕ} {k : Subfield ℂ} {A : Fin r → Mat2 ℂ}
  {occurring : ℂ → Finset (PWWeight r)}

theorem regular_preimage (h : ∀ i, (A i).det = tPi ^ d i)
    {z : ℂ} (hz : z ∈ modularExtRing k A) :
    ∃ x, periodEval k d A h x = z := by
  suffices modularExtRing k A ≤ (periodEval k d A h).range from this hz
  apply Algebra.adjoin_le
  rintro z (h' | ⟨i,p,q,rfl⟩)
  · rcases h' with rfl | h'
    · exact ⟨s k d, evalAt_s⟩
    · have : z = tPi⁻¹ := h'
      exact ⟨tate k d (-1), by erw [periodEval_tate, zpow_neg_one, this]⟩
  · exact ⟨block k d i p q, periodEval_block h i p q⟩

/-- No negative Tate factor is needed to evaluate a coefficient whose
Tate exponent is nonnegative. -/
theorem polynomial_of_coeff (h : ∀ i, (A i).det = tPi ^ d i)
    {w : PWWeight r} (hw : 0 ≤ w.b) {f : CoordH k d} (hf : f ∈ coefficientSpace k d w) :
    periodEval k d A h f ∈ modularRing k A := by
  let R := modularRing k A
  have ha (i : Fin r) (p q : Fin 2) : A i p q ∈ R :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, p, q, rfl⟩)
  have hm (i : Fin r) (u v : Fin 2 → k) : periodEval k d A h (matrixCoeff k d i u v) ∈ R := by
    simp only [matrixCoeff, map_smul, map_add, periodEval_block]
    exact R.add_mem (R.toSubmodule.smul_mem _ (R.add_mem (R.toSubmodule.smul_mem _ (ha i 0 0)) (R.toSubmodule.smul_mem _ (ha i 0 1))))
      (R.toSubmodule.smul_mem _ (R.add_mem (R.toSubmodule.smul_mem _ (ha i 1 0)) (R.toSubmodule.smul_mem _ (ha i 1 1))))
  have ht : tPi ^ w.b ∈ R := by
    rw [← Int.toNat_of_nonneg hw, zpow_natCast]
    exact R.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨uv, rfl⟩ := hf
    rw [map_mul, periodEval_tate, map_prod]
    exact R.mul_mem ht (R.prod_mem fun i _ => by rw [map_pow]; exact R.pow_mem (hm i _ _) _)
  | zero => rw [map_zero]; exact R.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact R.toSubmodule.smul_mem c hx

namespace PeterWeylRule

variable (pw : PeterWeylRule k d A occurring) (h : ∀ i, (A i).det = tPi ^ d i)
include pw h

theorem occurring_zero : occurring 0 = ∅ := by
  ext w
  have hz := pw.support (periodEval k d A h) evalAt_s (periodEval_block h) 0 w
  simpa using hz

/-- Expand any regular value as a sum indexed by its actual support.
Each term comes from the indicated coefficient space. -/
theorem expansion {z : ℂ} (hz : z ∈ modularExtRing k A) :
    ∃ f : ∀ w, coefficientSpace k d w,
      ∑ w ∈ occurring z, periodEval k d A h (f w) = z := by
  classical
  obtain ⟨x, rfl⟩ := regular_preimage h hz
  let T := LinearEquiv.ofBijective (DirectSum.coeLinearMap (coefficientSpace k d)) pw.internal
  have hs : occurring (periodEval k d A h x) = (T.symm x).support := by
    ext w
    exact (pw.support _ evalAt_s (periodEval_block h) x w).trans DFinsupp.mem_support_iff.symm
  refine ⟨fun w => T.symm x w, ?_⟩
  rw [hs, ← map_sum]
  apply congrArg
  have he := congrArg (DirectSum.coeLinearMap (coefficientSpace k d))
    (DirectSum.sum_support_of (T.symm x))
  simp only [map_sum, DirectSum.coeLinearMap_of] at he
  exact he.trans (T.apply_symm_apply x)

theorem occurring_nonempty {z : ℂ} (hz : z ∈ modularExtRing k A) (hn : z ≠ 0) :
    (occurring z).Nonempty := by
  obtain ⟨f, hf⟩ := pw.expansion h hz
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  rw [he, Finset.sum_empty] at hf
  exact hn hf.symm

theorem mem_modularRing_of_nonneg_b {z : ℂ} (hz : z ∈ modularExtRing k A)
    (hb : ∀ w ∈ occurring z, 0 ≤ w.b) : z ∈ modularRing k A := by
  obtain ⟨f, hf⟩ := pw.expansion h hz
  rw [← hf]
  exact (modularRing k A).sum_mem fun w hw => polynomial_of_coeff h (hb w hw) (f w).property

/-- Scaling by a nonzero base scalar preserves the support of a regular value. -/
theorem occurring_smul_regular {z : ℂ} (hz : z ∈ modularExtRing k A)
    {c : k} (hc : c ≠ 0) : occurring ((c : ℂ) * z) = occurring z := by
  obtain ⟨x, rfl⟩ := regular_preimage h hz
  have he : (c : ℂ) * periodEval k d A h x = periodEval k d A h (c • x) :=
    (map_smul (periodEval k d A h) c x).symm
  ext w
  rw [he, pw.support (periodEval k d A h) evalAt_s (periodEval_block h),
    pw.support (periodEval k d A h) evalAt_s (periodEval_block h), map_smul]
  simp [DirectSum.smul_apply, hc]

end PeterWeylRule

end NonPeriods.CoordH
