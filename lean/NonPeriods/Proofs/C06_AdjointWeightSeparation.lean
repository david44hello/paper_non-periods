-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# C06 — Adjoint Sen/Hodge–Tate Weight Separation and Uniform Separation from `K_low`

Proves the adjoint-weight separation reductions for Proposition 4.5 and Theorem 7.1:
1. Pure adjoint-weight arithmetic: for any interval `[lo, hi]` of length `≤ d_min - 1`
   and `d_i ≥ d_min ≥ 1`, `EndWeights lo hi ⊆ [1 - d_min, d_min - 1]`, while
   `± d_i ∈ AdjointSL2Weights d_i` lie strictly outside `EndWeights lo hi`.
2. For `d_min ≥ 2`, the Hodge–Tate intervals `[0, d_min - 1]` (lower-dimensional varieties
   and SNC pairs) and `[0, 1]` (abelian varieties and Baker logarithms) have length `≤ d_min - 1`.
3. Under `AdjointSeparationData k L d_min d A`, the kernel covers every `SL₂` factor,
   yielding the lower bound `3r ≤ trdeg_L L(A₁, …, A_r)`, while `det A_i = t^{d_i} ∈ L`
   eliminates one entry per `2 × 2` matrix to give the unconditional upper bound
   `trdeg_L L(A₁, …, A_r) ≤ 3r`, hence exact equality `trdeg_L L(A₁, …, A_r) = 3r`.
-/

@[expose] public section

open scoped IntermediateField.algebraAdjoinAdjoin Cardinal

namespace NonPeriods

private lemma tPi_ne_zero_c06 : tPi ≠ 0 := by
  unfold tPi
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero

private lemma adjoint_weight_arithmetic (d_min d_i : ℕ) (lo hi : ℤ)
    (_hd_min : 1 ≤ d_min) (hd_le : d_min ≤ d_i) (hlen : hi - lo ≤ (d_min : ℤ) - 1) :
    (∀ m ∈ EndWeights lo hi, 1 - (d_min : ℤ) ≤ m ∧ m ≤ (d_min : ℤ) - 1) ∧
    (d_i : ℤ) ∈ AdjointSL2Weights d_i ∧ -(d_i : ℤ) ∈ AdjointSL2Weights d_i ∧
    (d_i : ℤ) ∉ EndWeights lo hi ∧ -(d_i : ℤ) ∉ EndWeights lo hi := by
  have hEnd : ∀ m ∈ EndWeights lo hi, 1 - (d_min : ℤ) ≤ m ∧ m ≤ (d_min : ℤ) - 1 := by
    rintro m ⟨w₁, w₂, h1l, h1u, h2l, h2u, rfl⟩
    omega
  refine ⟨hEnd, ?_, ?_, ?_, ?_⟩
  · simp [AdjointSL2Weights]
  · simp [AdjointSL2Weights]
  · intro hmem
    have hbd := (hEnd (d_i : ℤ) hmem).2
    omega
  · intro hmem
    have hbd := (hEnd (-(d_i : ℤ)) hmem).1
    omega

private lemma low_dim_intervals (d_min : ℕ) (hd_min : 2 ≤ d_min) :
    ((d_min : ℤ) - 1) - 0 ≤ (d_min : ℤ) - 1 ∧ (1 : ℤ) - 0 ≤ (d_min : ℤ) - 1 := by
  omega

/-- Pick 3 generating entries from each `2 × 2` matrix `A i`:
if `A i 0 0 ≠ 0`, take `(A i 0 0, A i 0 1, A i 1 0)`;
otherwise take `(A i 0 0, A i 1 0, A i 1 1)`. -/
private noncomputable def threeEntries {r : ℕ} (A : Fin r → Mat2 ℂ) (p : Fin r × Fin 3) : ℂ :=
  let i := p.1
  if A i 0 0 ≠ 0 then
    match p.2 with
    | ⟨0, _⟩ => A i 0 0
    | ⟨1, _⟩ => A i 0 1
    | ⟨2, _⟩ => A i 1 0
  else
    match p.2 with
    | ⟨0, _⟩ => A i 0 0
    | ⟨1, _⟩ => A i 1 0
    | ⟨2, _⟩ => A i 1 1

private lemma adjoin_matEntries_eq_adjoin_threeEntries
    (k : Subfield ℂ) (L : IntermediateField k ℂ) {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
    (ht : tPi ∈ L) (hdet : ∀ i : Fin r, Matrix.det (A i) = tPi ^ (d i)) :
    IntermediateField.adjoin L (matEntries A) =
      IntermediateField.adjoin L (Set.range (threeEntries A)) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨i, p, q, rfl⟩
    set K := IntermediateField.adjoin L (Set.range (threeEntries A))
    have hmem_gen : ∀ j : Fin 3, threeEntries A (i, j) ∈ K := fun j =>
      IntermediateField.subset_adjoin L _ ⟨(i, j), rfl⟩
    have hdet_eq : A i 0 0 * A i 1 1 - A i 0 1 * A i 1 0 = tPi ^ (d i) := by
      have h := hdet i
      rw [Matrix.det_fin_two] at h
      exact h
    have hpow_mem : tPi ^ (d i) ∈ K :=
      K.pow_mem (IntermediateField.algebraMap_mem K ⟨tPi, ht⟩) (d i)
    by_cases h00 : A i 0 0 ≠ 0
    · have h00m : A i 0 0 ∈ K := by
        simpa [threeEntries, h00] using hmem_gen 0
      have h01m : A i 0 1 ∈ K := by
        simpa [threeEntries, h00] using hmem_gen 1
      have h10m : A i 1 0 ∈ K := by
        simpa [threeEntries, h00] using hmem_gen 2
      have h11m : A i 1 1 ∈ K := by
        have heq : A i 1 1 = (tPi ^ (d i) + A i 0 1 * A i 1 0) / A i 0 0 := by
          field_simp [h00]
          linear_combination hdet_eq
        rw [heq]
        exact K.div_mem (K.add_mem hpow_mem (K.mul_mem h01m h10m)) h00m
      fin_cases p <;> fin_cases q <;> assumption
    · push Not at h00
      have h00_if : ¬ (A i 0 0 ≠ 0) := by simp [h00]
      have h10 : A i 1 0 ≠ 0 := by
        intro h10z
        have hzero : (0 : ℂ) = tPi ^ (d i) := by
          simpa [h00, h10z] using hdet_eq
        exact pow_ne_zero (d i) tPi_ne_zero_c06 hzero.symm
      have h00m : A i 0 0 ∈ K := by
        simpa [threeEntries, h00_if] using hmem_gen 0
      have h10m : A i 1 0 ∈ K := by
        simpa [threeEntries, h00_if] using hmem_gen 1
      have h11m : A i 1 1 ∈ K := by
        simpa [threeEntries, h00_if] using hmem_gen 2
      have h01m : A i 0 1 ∈ K := by
        have heq : A i 0 1 = (A i 0 0 * A i 1 1 - tPi ^ (d i)) / A i 1 0 := by
          field_simp [h10]
          linear_combination -hdet_eq
        rw [heq]
        exact K.div_mem (K.sub_mem (K.mul_mem h00m h11m) hpow_mem) h10m
      fin_cases p <;> fin_cases q <;> assumption
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨⟨i, j⟩, rfl⟩
    apply IntermediateField.subset_adjoin L (matEntries A)
    dsimp only [threeEntries]
    split_ifs with h00
    · fin_cases j
      · exact ⟨i, 0, 0, rfl⟩
      · exact ⟨i, 0, 1, rfl⟩
      · exact ⟨i, 1, 0, rfl⟩
    · fin_cases j
      · exact ⟨i, 0, 0, rfl⟩
      · exact ⟨i, 1, 0, rfl⟩
      · exact ⟨i, 1, 1, rfl⟩

private lemma trdeg_adjoin_range_le {F E : Type} [Field F] [Field E] [Algebra F E]
    {ι : Type} (f : ι → E) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range f)) ≤ #ι := by
  have hadd := trdeg_add_eq (A := IntermediateField.adjoin F (Set.range f))
    F (Algebra.adjoin F (Set.range f))
  have halg : Algebra.trdeg (Algebra.adjoin F (Set.range f))
      (IntermediateField.adjoin F (Set.range f)) = 0 := trdeg_eq_zero
  rw [halg, add_zero] at hadd
  rw [← hadd]
  let S : Set E := Set.range f
  let R : Subalgebra F E := Algebra.adjoin F S
  let g : ι → R := fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let sR : Set R := Set.range g
  have hadj_top : Algebra.adjoin F sR = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmap : Subalgebra.map R.val (Algebra.adjoin F sR) = R := by
      rw [AlgHom.map_adjoin]
      have hset : R.val '' sR = S := by
        ext y
        simp [sR, g, S]
      rw [hset]
    have hx' : x.1 ∈ Subalgebra.map R.val (Algebra.adjoin F sR) := by
      rw [hmap]
      exact x.2
    rcases hx' with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have : Algebra.IsAlgebraic (Algebra.adjoin F sR) R := by
    constructor
    intro x
    have hx : x ∈ Algebra.adjoin F sR := by
      rw [hadj_top]
      trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin F sR)
  have hle : Algebra.trdeg F R ≤ #sR := Algebra.IsAlgebraic.trdeg_le_cardinalMk F sR
  exact hle.trans (Cardinal.mk_range_le (f := g))

private lemma adjoint_separation_trdeg_eq (k : Subfield ℂ) (L : IntermediateField k ℂ)
    (r d_min : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
    (h : AdjointSeparationData k L d_min d A) :
    Algebra.trdeg L (IntermediateField.adjoin L (matEntries A)) = (3 * r : Cardinal) := by
  have hcov : ∀ i : Fin r, h.kernelCoversFactor i := by
    intro i
    by_contra hnc
    have hsub := h.not_covers_imp_adj_subset i hnc
    have harith := adjoint_weight_arithmetic d_min (d i) h.lo h.hi h.hd_min (h.hd_ge i) h.h_len
    exact harith.2.2.2.1 (hsub harith.2.1)
  have hge : (3 * r : Cardinal) ≤ Algebra.trdeg L (IntermediateField.adjoin L (matEntries A)) :=
    h.orbit_trdeg_ge hcov
  have heq : IntermediateField.adjoin L (matEntries A) =
      IntermediateField.adjoin L (Set.range (threeEntries A)) :=
    adjoin_matEntries_eq_adjoin_threeEntries k L d A h.tPi_mem_L h.det_eq
  have hle : Algebra.trdeg L (IntermediateField.adjoin L (matEntries A)) ≤ (3 * r : Cardinal) := by
    rw [heq]
    have h1 := trdeg_adjoin_range_le (F := L) (E := ℂ) (threeEntries A)
    have hcard : #(Fin r × Fin 3) = (3 * r : Cardinal) := by
      simp [mul_comm]
    exact h1.trans_eq hcard
  exact le_antisymm hle hge

/-- **C06 (Proposition 4.5 & Theorem 7.1):** Adjoint Sen/Hodge–Tate weight separation
and uniform separation from lower-dimensional varieties, abelian varieties, and Baker
logarithms. -/
theorem c06_adjoint_weight_separation_and_low_dim_proved :
    (∀ (d_min d_i : ℕ) (lo hi : ℤ), 1 ≤ d_min → d_min ≤ d_i → hi - lo ≤ (d_min : ℤ) - 1 →
      (∀ m ∈ EndWeights lo hi, 1 - (d_min : ℤ) ≤ m ∧ m ≤ (d_min : ℤ) - 1) ∧
      (d_i : ℤ) ∈ AdjointSL2Weights d_i ∧ -(d_i : ℤ) ∈ AdjointSL2Weights d_i ∧
      (d_i : ℤ) ∉ EndWeights lo hi ∧ -(d_i : ℤ) ∉ EndWeights lo hi) ∧
    (∀ d_min : ℕ, 2 ≤ d_min →
      ((d_min : ℤ) - 1) - 0 ≤ (d_min : ℤ) - 1 ∧ (1 : ℤ) - 0 ≤ (d_min : ℤ) - 1) ∧
    (∀ (k : Subfield ℂ) (L : IntermediateField k ℂ) (r d_min : ℕ) (d : Fin r → ℕ)
      (A : Fin r → Mat2 ℂ),
      AdjointSeparationData k L d_min d A →
      Algebra.trdeg L (IntermediateField.adjoin L (matEntries A)) = (3 * r : Cardinal)) :=
  ⟨adjoint_weight_arithmetic, low_dim_intervals, adjoint_separation_trdeg_eq⟩

end NonPeriods

end
