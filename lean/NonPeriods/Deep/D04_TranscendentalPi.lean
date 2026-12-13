-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Finset.Image

/-!
# Transcendence of `π` over `ℚ` and over Any Algebraic Subfield of `ℂ`

Pure-Mathlib proof of Lindemann's theorem for `π`, eliminating the `Transcendental k Real.pi`
assumption from `c04_non_periodicity_pi_roots_and_volume`:

1. **`transcendental_pi_over_rat`**: `Transcendental ℚ (Real.pi : ℂ)`.
2. **`transcendental_real_pi_over_rat`**: `Transcendental ℚ Real.pi`.
3. **`transcendental_pi_over_algClosure`**: for every subfield `k : Subfield ℂ` whose elements are
   algebraic over `ℚ` (in particular `k = ℚ̄`), `Transcendental k (Real.pi : ℂ)`.
4. **`transcendental_tPi_over_algClosure`**: for every algebraic subfield `k : Subfield ℂ`,
   `Transcendental k tPi` where `tPi = 2 * π * i`.

The proof combines Euler's identity `Complex.exp (Real.pi * Complex.I) = -1` with symmetric
polynomial descent (`MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap`
and `Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`) and the Hermite-integral
approximation (`LindemannWeierstrass.exp_polynomial_approx`).
-/

@[expose] public section

open scoped BigOperators Nat Polynomial

namespace NonPeriods

section Helpers

/-- Any ring homomorphism commutes with `Multiset.esymm`. -/
private theorem ringHom_map_multiset_esymm {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (s : Multiset R) (k : ℕ) :
    f (s.esymm k) = (s.map f).esymm k := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.map_map, Function.comp_def,
    Multiset.powersetCard_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  rw [map_multiset_prod]

/-- Clearing denominators of a nonzero polynomial in `ℚ[X]` annihilating `α : ℂ` yields a nonzero
polynomial in `ℤ[X]` annihilating `α`. -/
private theorem exists_int_poly_aeval_eq_zero {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ P : ℤ[X], P ≠ 0 ∧ Polynomial.aeval α P = 0 := by
  rcases hα with ⟨q, hq_ne, hq_eval⟩
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdiv : ∀ i : ℕ, (q.coeff i).den ∣ D := by
    intro i
    by_cases hi : i ∈ q.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, Rat.den_zero]
      exact one_dvd D
  let coeffInt : ℕ → ℤ := fun i => (q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ)
  have hcoeff_cast : ∀ i : ℕ, (coeffInt i : ℚ) = (D : ℚ) * q.coeff i := by
    intro i
    dsimp only [coeffInt]
    have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).den_nz
    have hmul : ((D / (q.coeff i).den : ℕ) : ℚ) * ((q.coeff i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv i)
    calc (((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ)
      _ = ((q.coeff i).num : ℚ) * ((D / (q.coeff i).den : ℕ) : ℚ) := by push_cast; rfl
      _ = ((q.coeff i).num : ℚ) * ((D : ℚ) / ((q.coeff i).den : ℚ)) := by
          congr 1
          rw [eq_div_iff hden_ne]
          exact hmul
      _ = (D : ℚ) * (((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ)) := by ring
      _ = (D : ℚ) * q.coeff i := by rw [Rat.num_div_den]
  let P : ℤ[X] := ∑ i ∈ q.support, Polynomial.monomial i (coeffInt i)
  have hP_map : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
    ext i
    simp only [P, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ q.support
    · simp only [Finset.sum_ite_eq', hi, ↓reduceIte, eq_intCast]
      exact hcoeff_cast i
    · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hi, h0]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have h1 : Polynomial.C (D : ℚ) * q = 0 := by
      rw [← hP_map, hP0, Polynomial.map_zero]
    have hC_ne : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD_ne
    exact hq_ne ((mul_eq_zero.mp h1).resolve_left hC_ne)
  have hP_eval : Polynomial.aeval α P = 0 := by
    have hmap_comp : Polynomial.aeval α P = Polynomial.aeval α (P.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [hmap_comp, hP_map, map_mul, hq_eval, mul_zero]
  exact ⟨P, hP_ne, hP_eval⟩

/-- For any `d : ℕ` and `k : ℕ`, the `k`-th elementary symmetric polynomial of the `2^d` subset
sums `∑ j ∈ S, X j` (`S : Finset (Fin d)`) lies in `MvPolynomial.symmetricSubalgebra (Fin d) ℤ`. -/
private noncomputable def subsetSumsEsymm (d k : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin d) ℤ :=
  let M : Multiset (MvPolynomial (Fin d) ℤ) :=
    (Finset.univ : Finset (Finset (Fin d))).val.map (fun S => ∑ j ∈ S, MvPolynomial.X j)
  ⟨M.esymm k, by
    intro σ
    rw [MvPolynomial.rename_eq_aeval]
    have hhom := ringHom_map_multiset_esymm
      (MvPolynomial.aeval (fun j : Fin d => (MvPolynomial.X (σ j) : MvPolynomial (Fin d) ℤ))).toRingHom
      M k
    change (MvPolynomial.aeval (fun j : Fin d =>
      (MvPolynomial.X (σ j) : MvPolynomial (Fin d) ℤ))).toRingHom (M.esymm k) = M.esymm k
    rw [hhom]
    congr 1
    dsimp only [M]
    rw [Multiset.map_map]
    have hfun : ((MvPolynomial.aeval (fun j : Fin d =>
        (MvPolynomial.X (σ j) : MvPolynomial (Fin d) ℤ))).toRingHom ∘
        fun S : Finset (Fin d) => ∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin d) ℤ)) =
        (fun S : Finset (Fin d) => ∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin d) ℤ)) ∘
          Equiv.finsetCongr σ := by
      funext S
      simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
        MvPolynomial.aeval_X]
      change ∑ j ∈ S, (MvPolynomial.X (σ j) : MvPolynomial (Fin d) ℤ) =
        ∑ j ∈ S.map σ.toEmbedding, (MvPolynomial.X j : MvPolynomial (Fin d) ℤ)
      rw [Finset.sum_map]
      rfl
    rw [hfun, ← Multiset.map_map, Multiset.map_univ_val_equiv]⟩

/-- Evaluating `subsetSumsEsymm d k` via `aevalMultiset` at `Finset.univ.val.map γ` yields
the `k`-th elementary symmetric polynomial of the subset sums of `γ`. -/
private theorem aevalMultiset_subsetSumsEsymm {d : ℕ} (k : ℕ) (γ : Fin d → ℂ) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin d) ℤ (Finset.univ.val.map γ)
      (subsetSumsEsymm d k) =
    ((Finset.univ : Finset (Finset (Fin d))).val.map (fun S => ∑ j ∈ S, γ j)).esymm k := by
  rw [MvPolynomial.symmetricSubalgebra.aevalMultiset_map]
  change MvPolynomial.aeval γ
    (((Finset.univ : Finset (Finset (Fin d))).val.map
      (fun S => ∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin d) ℤ))).esymm k) = _
  rw [show MvPolynomial.aeval γ _ =
      (MvPolynomial.aeval γ).toRingHom _ from rfl,
    ringHom_map_multiset_esymm, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun S _ => ?_
  simp

/-- From a polynomial `P : ℤ[X]` with `P ≠ 0` and root `α₀ = I * π`, construct an integer
polynomial `f : ℤ[X]` with `f.eval 0 ≠ 0` and a positive integer `q ≥ 1` such that
`(q : ℂ) + ((f.aroots ℂ).map Complex.exp).sum = 0`. -/
private theorem exists_lindemann_poly_of_alg_I_mul_pi
    (P : ℤ[X]) (hP_ne : P ≠ 0) (hP_root : Polynomial.aeval (Complex.I * (Real.pi : ℂ)) P = 0) :
    ∃ (f : ℤ[X]) (q : ℕ), f.eval 0 ≠ 0 ∧ 1 ≤ q ∧
      (q : ℂ) + ((f.aroots ℂ).map Complex.exp).sum = 0 := by
  have hP_split : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  let rs : Multiset ℂ := P.aroots ℂ
  let d : ℕ := rs.card
  let a : ℤ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have haC_ne : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  -- Enumerate the multiset `rs` of roots of `P` by `α : Fin d → ℂ`.
  let e : Fin d ≃ Fin rs.toList.length :=
    Fin.castOrderIso (Multiset.length_toList rs).symm |>.toEquiv
  let α : Fin d → ℂ := fun j => rs.toList.get (e j)
  have hrs_eq : Finset.univ.val.map α = rs := by
    have hlist : List.ofFn α = rs.toList.map id := by
      rw [List.map_id]
      apply List.ext_getElem
      · simp [d]
      · intro n h1 h2
        simp [α, e]
    have h1 : (Finset.univ.val.map α : Multiset ℂ) = ↑(List.ofFn α) := by
      simp
    rw [h1, hlist, List.map_id, Multiset.coe_toList]
  -- `Complex.I * Real.pi` lies in `rs`, hence equals `α j₀` for some `j₀ : Fin d`.
  have hmem_rs : Complex.I * (Real.pi : ℂ) ∈ rs := by
    rw [Polynomial.mem_aroots]
    exact ⟨hP_ne, hP_root⟩
  have hex_j0 : ∃ j₀ : Fin d, α j₀ = Complex.I * (Real.pi : ℂ) := by
    rw [← hrs_eq, Multiset.mem_map] at hmem_rs
    rcases hmem_rs with ⟨j₀, _, hj₀⟩
    exact ⟨j₀, hj₀⟩
  rcases hex_j0 with ⟨j₀, hj₀⟩
  -- Euler product: `∏ j : Fin d, (exp (α j) + 1) = 0`, expanding to `∑ S, exp (∑ j ∈ S, α j) = 0`.
  have hprod_zero : (∏ j : Fin d, (Complex.exp (α j) + 1)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    rw [hj₀, mul_comm, Complex.exp_pi_mul_I]
    ring
  have hsum_exp_zero : (∑ S : Finset (Fin d), Complex.exp (∑ j ∈ S, α j)) = 0 := by
    have hexpand : (∏ j : Fin d, (Complex.exp (α j) + 1)) =
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, ∏ j ∈ S, Complex.exp (α j) :=
      Finset.prod_add_one (f := fun j => Complex.exp (α j)) Finset.univ
    rw [hprod_zero] at hexpand
    have hpow : (Finset.univ : Finset (Fin d)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow] at hexpand
    have hcongr : (∑ S : Finset (Fin d), Complex.exp (∑ j ∈ S, α j)) =
        ∑ S : Finset (Fin d), ∏ j ∈ S, Complex.exp (α j) :=
      Finset.sum_congr rfl fun S _ => Complex.exp_sum S α
    rw [hcongr, ← hexpand]
  -- Split all `2^d` subset sums into zero sums (count `q ≥ 1`) and nonzero sums (`nzSums`).
  let allSums : Multiset ℂ :=
    (Finset.univ : Finset (Finset (Fin d))).val.map (fun S => ∑ j ∈ S, α j)
  let zeroSums : Multiset ℂ := allSums.filter (· = 0)
  let nzSums : Multiset ℂ := allSums.filter (· ≠ 0)
  let q : ℕ := zeroSums.card
  have hq_pos : 1 ≤ q := by
    have h0_mem : (0 : ℂ) ∈ zeroSums := by
      rw [Multiset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [Multiset.mem_map]
      exact ⟨∅, Finset.mem_univ (∅ : Finset (Fin d)), by simp⟩
    exact Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩)
  have hallSums_split : allSums = zeroSums + nzSums :=
    (Multiset.filter_add_not (fun z : ℂ => z = 0) allSums).symm
  have hzeroSums_eq : zeroSums = Multiset.replicate q (0 : ℂ) := by
    rw [Multiset.eq_replicate]
    exact ⟨rfl, fun z hz => (Multiset.mem_filter.mp hz).2⟩
  have hsum_split : (q : ℂ) + (nzSums.map Complex.exp).sum = 0 := by
    have h1 : (allSums.map Complex.exp).sum = 0 := by
      dsimp only [allSums]
      rw [Multiset.map_map, Function.comp_def]
      exact hsum_exp_zero
    rw [hallSums_split, Multiset.map_add, Multiset.sum_add, hzeroSums_eq,
      Multiset.map_replicate, Multiset.sum_replicate, Complex.exp_zero, nsmul_eq_mul, mul_one] at h1
    exact h1
  -- Build monic `R_int : ℤ[X]` whose complex roots are `allScaled = allSums.map (a • ·)`.
  let allScaled : Multiset ℂ := allSums.map (fun z => (a : ℂ) * z)
  have hallScaled_esymm : ∀ k : ℕ, allScaled.esymm k ∈ Set.range (algebraMap ℤ ℂ) := by
    intro k
    have heq : allScaled =
        (Finset.univ : Finset (Finset (Fin d))).val.map (fun S => ∑ j ∈ S, (a : ℂ) * α j) := by
      dsimp only [allScaled, allSums]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun S _ => ?_
      simp [Finset.mul_sum]
    rw [heq, ← aevalMultiset_subsetSumsEsymm k (fun j => (a : ℂ) * α j)]
    have hmap_eq : Finset.univ.val.map (fun j => (a : ℂ) * α j) = rs.map (a • ·) := by
      rw [← hrs_eq, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ => ?_
      simp [zsmul_eq_mul]
    rw [hmap_eq]
    exact MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap hP_split
  let R_C : ℂ[X] := (allScaled.map (fun w => Polynomial.X - Polynomial.C w)).prod
  have hR_C_coeff_int : ∀ k : ℕ, ∃ z : ℤ, (z : ℂ) = R_C.coeff k := by
    intro k
    by_cases hk : k ≤ allScaled.card
    · rw [Multiset.prod_X_sub_C_coeff allScaled hk]
      rcases hallScaled_esymm (allScaled.card - k) with ⟨z, hz⟩
      refine ⟨(-1 : ℤ) ^ (allScaled.card - k) * z, ?_⟩
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← hz]
      rfl
    · push Not at hk
      refine ⟨0, ?_⟩
      have hdeg : R_C.natDegree ≤ allScaled.card := by
        refine (Polynomial.natDegree_multiset_prod_le
          (allScaled.map (fun w => Polynomial.X - Polynomial.C w))).trans ?_
        simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk), Int.cast_zero]
  choose rCoeff hrCoeff using hR_C_coeff_int
  -- Shift by `q` to divide out `X^q` and obtain `B : ℤ[X]` with roots `nzSums.map (a • ·)`.
  let nzScaled : Multiset ℂ := nzSums.map (fun z => (a : ℂ) * z)
  have hallScaled_split : allScaled = Multiset.replicate q (0 : ℂ) + nzScaled := by
    dsimp only [allScaled, nzScaled]
    rw [hallSums_split, Multiset.map_add, hzeroSums_eq, Multiset.map_replicate, mul_zero]
  let B_C : ℂ[X] := (nzScaled.map (fun w => Polynomial.X - Polynomial.C w)).prod
  have hR_C_eq : R_C = Polynomial.X ^ q * B_C := by
    dsimp only [R_C, B_C]
    rw [hallScaled_split, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, Polynomial.C_0, sub_zero]
  have hB_C_deg : B_C.natDegree = nzScaled.card := by
    have h1 : B_C.natDegree = ((nzScaled.map (fun w => Polynomial.X - Polynomial.C w)).map
        Polynomial.natDegree).sum :=
      Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp => by
        rcases Multiset.mem_map.mp hp with ⟨w, _, rfl⟩
        exact Polynomial.monic_X_sub_C w)
    rw [h1, Multiset.map_map]
    simp
  let B : ℤ[X] := ∑ k ∈ Finset.range (nzScaled.card + 1), Polynomial.monomial k (rCoeff (k + q))
  have hB_map : B.map (algebraMap ℤ ℂ) = B_C := by
    ext k
    simp only [B, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hk : k ≤ nzScaled.card
    · have hmem : k ∈ Finset.range (nzScaled.card + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      change (rCoeff (k + q) : ℂ) = B_C.coeff k
      rw [hrCoeff (k + q), hR_C_eq, mul_comm, Polynomial.coeff_mul_X_pow]
    · push Not at hk
      have hmem : k ∉ Finset.range (nzScaled.card + 1) :=
        Finset.mem_range.not.mpr (by omega)
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hB_C_deg.symm ▸ hk)).symm
  -- Finally scale `X ↦ a * X`: `f := B.comp (C a * X) : ℤ[X]` has complex roots `nzSums`!
  let f : ℤ[X] := B.comp (Polynomial.C a * Polynomial.X)
  have hf_map : f.map (algebraMap ℤ ℂ) =
      Polynomial.C ((a : ℂ) ^ nzSums.card) * (nzSums.map (fun β => Polynomial.X - Polynomial.C β)).prod := by
    have hcomp : f.map (algebraMap ℤ ℂ) =
        (B.map (algebraMap ℤ ℂ)).comp (Polynomial.C (a : ℂ) * Polynomial.X) := by
      simp [f, Polynomial.map_comp]
    rw [hcomp, hB_map]
    dsimp only [B_C, nzScaled]
    rw [Multiset.map_map, Polynomial.multiset_prod_comp]
    have hfac : ∀ β : ℂ,
        (Polynomial.X - Polynomial.C ((a : ℂ) * β)).comp (Polynomial.C (a : ℂ) * Polynomial.X) =
        Polynomial.C (a : ℂ) * (Polynomial.X - Polynomial.C β) := by
      intro β
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
    have hprod_eq : ((nzSums.map (fun z => Polynomial.X - Polynomial.C ((a : ℂ) * z))).map
        (fun p => p.comp (Polynomial.C (a : ℂ) * Polynomial.X))).prod =
        (nzSums.map (fun β => Polynomial.C (a : ℂ) * (Polynomial.X - Polynomial.C β))).prod := by
      rw [Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun β _ => hfac β
    simp only [Function.comp_def]
    rw [hprod_eq, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, map_pow]
  have hf_aroots : f.aroots ℂ = nzSums := by
    change (f.map (algebraMap ℤ ℂ)).roots = nzSums
    rw [hf_map, Polynomial.roots_C_mul _ (pow_ne_zero _ haC_ne)]
    exact Polynomial.roots_multiset_prod_X_sub_C nzSums
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have h0C : (f.map (algebraMap ℤ ℂ)).eval 0 = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      have : Polynomial.aeval (0 : ℂ) f = ((f.eval 0 : ℤ) : ℂ) := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      rw [this, h0, Int.cast_zero]
    rw [hf_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at h0C
    have hprod0 : (nzSums.map (fun β => (Polynomial.X - Polynomial.C β).eval 0)).prod = 0 := by
      have h1 := (mul_eq_zero.mp h0C).resolve_left (pow_ne_zero _ haC_ne)
      simpa [Multiset.map_map] using h1
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    rcases hprod0 with ⟨β, hβ_mem, hβ_eval⟩
    have hβ0 : β = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        neg_eq_zero] at hβ_eval
      exact hβ_eval
    exact (Multiset.mem_filter.mp hβ_mem).2 hβ0
  exact ⟨f, q, hf_eval0, hq_pos, by rwa [hf_aroots]⟩

end Helpers

/-! ## Main Transcendence Theorems for `π` and `tPi = 2πi` -/

/-- **Theorem 1 (`transcendental_pi_over_rat`):** `Real.pi` (viewed in `ℂ`) is transcendental over
`ℚ`. -/
theorem transcendental_pi_over_rat : Transcendental ℚ (Real.pi : ℂ) := by
  intro halg_pi
  have halg_I : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun p : ℚ[X] => p.coeff 2) h
      simp [Polynomial.coeff_one] at h0
    · simp [Complex.I_sq]
  have halg_Ipi : IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) := halg_I.mul halg_pi
  rcases exists_int_poly_aeval_eq_zero halg_Ipi with ⟨P, hP_ne, hP_root⟩
  rcases exists_lindemann_poly_of_alg_I_mul_pi P hP_ne hP_root with
    ⟨f, q, hf0, hq_pos, hsum_exp⟩
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hf0
    exact hf0 rfl
  let L : ℤ := f.leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  rcases LindemannWeierstrass.exp_polynomial_approx f hf0 with ⟨c, happrox⟩
  -- Choose a real constant `K ≥ 0` bounding `(|L| ^ f.natDegree) * |c|`.
  let K : ℝ := (|L| : ℝ) ^ f.natDegree * |c|
  have hK_nonneg : 0 ≤ K := by positivity
  let M : ℝ := ((f.aroots ℂ).card : ℝ) * K
  have hM_nonneg : 0 ≤ M := by positivity
  -- Since `K ^ k / k! → 0`, pick `N₀` such that `M * (K ^ k / k!) < 1` for all `k ≥ N₀`.
  have htend : Filter.Tendsto (fun k : ℕ => M * (K ^ k / (k ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (Real.summable_pow_div_factorial K).tendsto_atTop_zero.const_mul M
  rw [Metric.tendsto_atTop] at htend
  rcases htend 1 zero_lt_one with ⟨N₀, hN₀⟩
  -- Pick a prime `p` strictly exceeding `(f.eval 0).natAbs`, `q`, `L.natAbs`, and `N₀ + 1`.
  let Bnd : ℕ := max (f.eval 0).natAbs (max q (max L.natAbs (N₀ + 1))) + 1
  rcases Nat.exists_infinite_primes Bnd with ⟨p, hp_ge, hp_prime⟩
  have hp_gt_f0 : p > (f.eval 0).natAbs := by omega
  have hp_gt_q : q < p := by omega
  have hp_gt_L : L.natAbs < p := by omega
  have hp_sub_ge : N₀ ≤ p - 1 := by omega
  rcases happrox p hp_gt_f0 hp_prime with ⟨nₚ, hnp_ndvd, gₚ, hgp_deg, hgp_bound⟩
  -- Scale by `L ^ (p * f.natDegree)` so `∑ r ∈ f.aroots ℂ, aeval r gₚ` becomes an integer `v : ℤ`.
  have hsplit_f : (f.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hsum_int :
      L ^ (p * f.natDegree) • ((f.aroots ℂ).map (fun r => Polynomial.aeval r gₚ)).sum ∈
        Set.range (algebraMap ℤ ℂ) :=
    Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap f gₚ L (p * f.natDegree)
      dvd_rfl (hgp_deg.trans (Nat.sub_le _ _)) hsplit_f
  rcases hsum_int with ⟨v, hv⟩
  -- Consider the algebraic integer sum `S = L^(p * deg f) * ∑_{r ∈ aroots f} (nₚ * exp r - p * gₚ(r))`.
  let S : ℂ := ((L : ℂ) ^ (p * f.natDegree)) *
    ((f.aroots ℂ).map (fun r => (nₚ : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r gₚ)).sum
  let mint : ℤ := -((q : ℤ) * L ^ (p * f.natDegree) * nₚ) - (p : ℤ) * v
  have hS_eq : S = (mint : ℂ) := by
    have hsum_sub :
        ∀ (m : Multiset ℂ) (u w : ℂ → ℂ),
          (m.map (fun r => u r - w r)).sum = (m.map u).sum - (m.map w).sum := by
      intro m u w
      refine Multiset.induction_on m (by simp) fun a s ih => ?_
      simp [ih]
      ring
    have hsum_mul :
        ∀ (m : Multiset ℂ) (c : ℂ) (u : ℂ → ℂ),
          (m.map (fun r => c * u r)).sum = c * (m.map u).sum := by
      intro m c u
      refine Multiset.induction_on m (by simp) fun a s ih => ?_
      simp [ih, mul_add]
    have hsum_exp' : ((f.aroots ℂ).map Complex.exp).sum = -(q : ℂ) :=
      eq_neg_of_add_eq_zero_right hsum_exp
    have hv' : (L : ℂ) ^ (p * f.natDegree) *
        ((f.aroots ℂ).map (fun r => Polynomial.aeval r gₚ)).sum = (v : ℂ) := by
      simpa [zsmul_eq_mul] using hv.symm
    dsimp only [S, mint]
    rw [hsum_sub, hsum_mul, hsum_mul, hsum_exp', mul_sub]
    have hterm2 : (L : ℂ) ^ (p * f.natDegree) *
        ((p : ℂ) * ((f.aroots ℂ).map (fun r => Polynomial.aeval r gₚ)).sum) =
        (p : ℂ) * (v : ℂ) := by
      rw [mul_left_comm, hv']
    rw [hterm2]
    push_cast
    ring
  -- Lower bound: `mint` is not divisible by prime `p`, hence `mint ≠ 0`, so `1 ≤ ‖S‖`.
  have hmint_ndvd : ¬ ((p : ℤ) ∣ mint) := by
    intro hdvd
    have hdvd1 : (p : ℤ) ∣ -((q : ℤ) * L ^ (p * f.natDegree) * nₚ) := by
      have h1 : (p : ℤ) ∣ mint + (p : ℤ) * v := dvd_add hdvd (dvd_mul_right _ _)
      simpa [mint] using h1
    have hdvd2 : (p : ℤ) ∣ (q : ℤ) * L ^ (p * f.natDegree) * nₚ := dvd_neg.mp hdvd1
    have hdvd_nat : p ∣ q * L.natAbs ^ (p * f.natDegree) * nₚ.natAbs := by
      have h := Int.natCast_dvd.mp hdvd2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    rcases hp_prime.dvd_mul.mp hdvd_nat with hqL | hn
    · rcases hp_prime.dvd_mul.mp hqL with hq_nat | hL_pow
      · exact absurd (Nat.le_of_dvd (by omega) hq_nat) (by omega)
      · have hL_nat : p ∣ L.natAbs := hp_prime.dvd_of_dvd_pow hL_pow
        exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) hL_nat) (by omega)
    · exact hnp_ndvd (Int.natCast_dvd.mpr hn)
  have hmint_ne : mint ≠ 0 := fun h0 => hmint_ndvd (h0 ▸ dvd_zero _)
  have hS_lower : (1 : ℝ) ≤ ‖S‖ := by
    rw [hS_eq, Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |mint| := Int.one_le_abs hmint_ne
    exact_mod_cast h1
  -- Upper bound: `‖S‖ ≤ M * (K ^ (p - 1) / (p - 1)!) < 1`.
  have hS_upper : ‖S‖ ≤ M * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
    dsimp only [S]
    rw [norm_mul, Complex.norm_pow, Complex.norm_intCast]
    have hsum_norm :
        ‖((f.aroots ℂ).map (fun r =>
          (nₚ : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r gₚ)).sum‖ ≤
        ((f.aroots ℂ).card : ℝ) * (|c| ^ p / ((p - 1)! : ℝ)) := by
      have hms_bound : ∀ (m : Multiset ℂ) (g : ℂ → ℂ) (B : ℝ),
          (∀ r ∈ m, ‖g r‖ ≤ B) → ‖(m.map g).sum‖ ≤ (m.card : ℝ) * B := by
        intro m g B
        refine Multiset.induction_on m ?_ ?_
        · intro _; simp
        · intro a s ih hle
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          push_cast
          calc ‖g a + (s.map g).sum‖
            _ ≤ ‖g a‖ + ‖(s.map g).sum‖ := norm_add_le _ _
            _ ≤ B + (s.card : ℝ) * B :=
                add_le_add (hle a (Multiset.mem_cons_self a s))
                  (ih fun r hr => hle r (Multiset.mem_cons_of_mem hr))
            _ = ((s.card : ℝ) + 1) * B := by ring
      apply hms_bound
      intro r hr
      have hb := hgp_bound hr
      simp only [zsmul_eq_mul, nsmul_eq_mul] at hb
      refine hb.trans ?_
      exact div_le_div_of_nonneg_right
        ((le_abs_self (c ^ p)).trans_eq (abs_pow c p)) (Nat.cast_nonneg _)
    calc |(L : ℝ)| ^ (p * f.natDegree) *
          ‖((f.aroots ℂ).map (fun r =>
            (nₚ : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r gₚ)).sum‖
      _ ≤ |(L : ℝ)| ^ (p * f.natDegree) *
            (((f.aroots ℂ).card : ℝ) * (|c| ^ p / ((p - 1)! : ℝ))) := by
          gcongr
      _ = M * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
          have hLcast : |(L : ℝ)| = (|L| : ℝ) := by simp
          have hKpow : (|L| : ℝ) ^ (p * f.natDegree) * |c| ^ p = K * K ^ (p - 1) := by
            dsimp only [K]
            rw [mul_comm p f.natDegree, pow_mul, ← mul_pow, ← pow_succ',
              Nat.sub_add_cancel hp_prime.one_le]
          dsimp only [M]
          rw [hLcast]
          calc (|L| : ℝ) ^ (p * f.natDegree) *
                (((f.aroots ℂ).card : ℝ) * (|c| ^ p / ((p - 1)! : ℝ)))
            _ = ((f.aroots ℂ).card : ℝ) *
                  (((|L| : ℝ) ^ (p * f.natDegree) * |c| ^ p) / ((p - 1)! : ℝ)) := by ring
            _ = ((f.aroots ℂ).card : ℝ) * ((K * K ^ (p - 1)) / ((p - 1)! : ℝ)) := by rw [hKpow]
            _ = ((f.aroots ℂ).card : ℝ) * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by ring
  have hS_lt_one : ‖S‖ < 1 := by
    refine hS_upper.trans_lt ?_
    have hdist := hN₀ (p - 1) hp_sub_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  linarith

/-- `Real.pi` (in `ℝ`) is transcendental over `ℚ`. -/
theorem transcendental_real_pi_over_rat : Transcendental ℚ Real.pi := by
  intro halg
  apply transcendental_pi_over_rat
  rcases halg with ⟨p, hp_ne, hp_eval⟩
  refine ⟨p, hp_ne, ?_⟩
  have h := congrArg Complex.ofReal hp_eval
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using h

/-- **Theorem 2 (`transcendental_pi_over_algClosure`):** For every subfield `k : Subfield ℂ`
whose elements are algebraic over `ℚ` (in particular `k = ℚ̄`), `(Real.pi : ℂ)` is transcendental
over `k`. -/
theorem transcendental_pi_over_algClosure (k : Subfield ℂ)
    (hk : ∀ x ∈ k, IsAlgebraic ℚ x) :
    Transcendental k (Real.pi : ℂ) := by
  have : Algebra.IsAlgebraic ℚ k := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic ℚ (x : ℂ) := hk x.1 x.2
    rcases hx with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p, hp_ne, ?_⟩
    apply Subtype.ext
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hp_eval
  exact (Algebra.IsAlgebraic.transcendental_iff (R := ℚ) (S := k) (a := (Real.pi : ℂ))).mp
    transcendental_pi_over_rat

/-- Corollary: the fundamental Tate period `tPi = 2 * π * i` is transcendental over every
algebraic subfield `k : Subfield ℂ`. -/
theorem transcendental_tPi_over_algClosure (k : Subfield ℂ)
    (hk : ∀ x ∈ k, IsAlgebraic ℚ x) :
    Transcendental k tPi := by
  have hpi : Transcendental ℚ (Real.pi : ℂ) := transcendental_pi_over_rat
  have htPi_rat : Transcendental ℚ tPi := by
    intro halg_tPi
    apply hpi
    have halg_inv : IsAlgebraic ℚ ((2 * Complex.I : ℂ)⁻¹) := by
      refine ⟨4 * Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h
        have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
        simp at h0
      · have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        simp only [map_add, map_mul, map_ofNat, map_pow, Polynomial.aeval_X, map_one, inv_pow,
          mul_pow, Complex.I_sq]
        field_simp [hI]
        ring
    have hprod : tPi * (2 * Complex.I : ℂ)⁻¹ = (Real.pi : ℂ) := by
      dsimp only [tPi]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hI]
    rw [← hprod]
    exact halg_tPi.mul halg_inv
  have : Algebra.IsAlgebraic ℚ k := by
    refine ⟨fun x => ?_⟩
    rcases hk x.1 x.2 with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p, hp_ne, ?_⟩
    apply Subtype.ext
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hp_eval
  exact (Algebra.IsAlgebraic.transcendental_iff (R := ℚ) (S := k) (a := tPi)).mp htPi_rat

end NonPeriods

end
