-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.ModularForms.Newforms.MultiplicityOne
public import TauCeti.NumberTheory.ModularForms.Newforms.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
public import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
public import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne
public import TauCeti.NumberTheory.ModularForms.Fricke.Involution
public import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
public import TauCeti.NumberTheory.ModularForms.Parity
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# Newform lines, adjoints and critical periods

We work with normalized newforms on Γ₁(N). Critical values use the
entire L-function, including outside the domain of absolute convergence
of the Dirichlet series. The analytic period is evaluated on an explicit
modular symbol with rational coefficients.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep

open TauCeti HeckeRing.GL2 Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate
open ModularForm

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ## Proposition 5.1. The good Hecke eigenspace and its Fricke partner -/

open _root_.UpperHalfPlane hiding I

/-- The new eigenline with its own nebentypus and complete system of good eigenvalues. -/
def newLine (f : Newform N k) := cuspFormsNewEigenspace k f.χ f.eigenvalue

theorem newLine_rank (f : Newform N k) : Module.finrank ℂ (newLine f) = 1 := by
  let x : cuspFormCharSpace k f.χ := ⟨f.toCuspForm, f.mem_charSpace⟩
  have hx : x ∈ cuspFormsNewEigenspace k f.χ f.eigenvalue :=
    mem_cuspFormsNewEigenspace_iff.mpr ⟨f.isEigen, f.isNew⟩
  exact finrank_cuspFormsNewEigenspace_eq_one hx (fun he =>
    f.ne_zero (congrArg Subtype.val he))

/-- Fricke carries the newform to a *nonzero* vector in the conjugate
eigenline. The nebentypus is inverted and the old space there is orthogonal. -/
theorem prop_5_1_fricke_partner (f : Newform N k) :
    Module.finrank ℂ (newLine f) = 1 ∧ Module.finrank ℂ (newLine f.conj) = 1 ∧
    f.conj.χ = f.χ⁻¹ ∧
    normalizedFrickeOperatorCusp k f.toCuspForm =
      f.frickePseudoEigenvalue • f.conj.toCuspForm ∧
    normalizedFrickeOperatorCusp k f.toCuspForm ≠ 0 ∧
    normalizedFrickeOperatorCusp k f.toCuspForm ∈
      CuspForm.peterssonOrthogonal (cuspFormsOld N k ⊓ cuspFormCharSpace k f.χ⁻¹) := by
  refine ⟨newLine_rank f, newLine_rank f.conj, f.χ_conj,
    f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul, ?_, ?_⟩
  · rw [f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul]
    exact smul_ne_zero (norm_ne_zero_iff.mp (by rw [f.norm_frickePseudoEigenvalue]; norm_num))
      f.conj.ne_zero
  · have hf : f.conj.toCuspForm ∈ cuspFormsNew N k ⊓ cuspFormCharSpace k f.conj.χ :=
      ⟨f.conj.isNew, f.conj.mem_charSpace⟩
    rw [cuspFormsNew_inf_cuspFormCharSpace, f.χ_conj] at hf
    rw [f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul]
    exact Submodule.smul_mem _ _ hf.1

/-- The unramified adjoint relation is stated for the actual Fourier
coefficient and the conjugate eigenvalue. -/
theorem prop_5_1_good_prime (f : Newform N k) {p : ℕ} (hp : p.Prime) (hN : p.Coprime N) :
    (qExpansion 1 f.toCuspForm).coeff p =
      (f.χ (ZMod.unitOfCoprime p hN) : ℂ) * f.conj.eigenvalue ⟨p, hp.pos⟩ hN := by
  rw [Newform.eigenvalue_conj f ⟨p, hp.pos⟩ hN]
  exact (f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm
    ⟨p, hp.pos⟩ hN).trans (f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hN)

/-- Real coefficients give a quadratic self-twist on the good coefficients.
The no-self-twist input is used only to exclude the nontrivial character. -/
def NoQuadraticSelfTwist (f : Newform N k) : Prop :=
  ∀ χ : (ZMod N)ˣ →* ℂˣ, χ ^ 2 = 1 →
    (∀ p : ℕ, p.Prime → ∀ h : p.Coprime N,
      (qExpansion 1 f.toCuspForm).coeff p =
        (χ (ZMod.unitOfCoprime p h) : ℂ) * (qExpansion 1 f.toCuspForm).coeff p) → χ = 1

theorem prop_5_2_real_iff_trivial (f : Newform N k) (h : NoQuadraticSelfTwist f) :
    (∀ n, ((qExpansion 1 f.toCuspForm).coeff n).im = 0) ↔ f.χ = 1 := by
  rw [← f.isSelfDual_iff_forall_im_coeff_eq_zero]
  refine ⟨fun hr => h f.χ ?_ ?_, f.isSelfDual_of_χ_eq_one⟩
  · rw [pow_two]
    refine (congrArg (· * f.χ) hr.inv_χ.symm).trans ?_
    apply MonoidHom.ext
    intro a
    simp
  · intro p hp hN
    have he := prop_5_1_good_prime f hp hN
    rw [f.isSelfDual_iff_conj_eq.mp hr] at he
    exact he.trans (congrArg (_ * ·)
      (f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨p, hp.pos⟩ hN).symm)

/-- The parity, Fricke sign and exact conversion of Petersson normalizations.
The index is taken after adjoining the center, so it counts effective cosets. -/
theorem prop_5_2_real_fricke_and_norm (f : Newform N k) (h : NoQuadraticSelfTwist f)
    (hr : ∀ n, ((qExpansion 1 f.toCuspForm).coeff n).im = 0) :
    f.χ = 1 ∧ Even k ∧
    (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      normalizedFrickeOperatorCusp k f.toCuspForm = ε • f.toCuspForm) ∧
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k,
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) g = f.toCuspForm ∧
      g.peterssonInnerCosets g ≠ 0 ∧
      f.toCuspForm.peterssonInnerCosets f.toCuspForm =
        ((Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter : ℂ) *
          g.peterssonInnerCosets g := by
  have he := (prop_5_2_real_iff_trivial f h).mp hr
  refine ⟨he, ?_, ⟨f.frickeSign he, f.frickeSign_eq_one_or_neg_one he,
    f.normalizedFrickeOperatorCusp_eq_frickeSign_smul he⟩, ?_⟩
  · rcases Int.even_or_odd k with hk | hk
    · exact hk
    · have hp := char_neg_one_of_mem_cuspFormCharSpace f.mem_charSpace f.ne_zero
      rw [he, hk.neg_one_zpow] at hp
      norm_num at hp
  · have hf := f.mem_charSpace
    rw [he, cuspFormCharSpace_one_eq_range] at hf
    obtain ⟨g, hg⟩ := hf
    rw [CuspForm.restrictₗ_apply] at hg
    have hm := CuspForm.peterssonInnerCosets_restrict_restrict (Gamma1_map_le_Gamma0_map N) g g
    rw [hg] at hm
    refine ⟨g, hg, ?_, hm⟩
    intro hz
    rw [hz, mul_zero] at hm
    exact f.ne_zero ((CuspForm.peterssonInnerCosets_self_eq_zero _).mp hm)

/-! ## Proposition 5.2. Critical modular symbols -/

open Complex MeasureTheory MvPolynomial OnePoint TauCeti.ModularSymbols
open _root_.UpperHalfPlane hiding I

/-- The rational monomial defining the symbol for critical index `j+1`. -/
def criticalMonomial {w j : ℕ} (hj : j ≤ w) : homogeneousSubmodule (Fin 2) ℚ w :=
  ⟨X 0 ^ j * X 1 ^ (w - j), by
    simpa [Nat.add_sub_cancel' hj] using
      (isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) j).mul (isHomogeneous_X_pow 1 (w - j))⟩

/-- The symbol oriented from zero to infinity has Mellin factor `i^(j+1)`. -/
theorem critical_symbol_eq_completed (f : Newform N k) (hk : 0 < k)
    {w j : ℕ} (hw : k = w + 2) (hj : j ≤ w) :
    periodMap ℚ (Gamma1 N) hw f.toCuspForm
        (symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ) (criticalMonomial hj)) =
      I ^ (j + 1) * Λ hk f.toCuspForm (↑j + 1) := by
  have horient (F : UpperHalfPlane → ℂ) :
      cuspIntegral F ((0 : ℚ) : OnePoint ℚ) ∞ = I * ∫ t in Set.Ioi (0 : ℝ), resToImagAxis F t := by
    have h := cuspIntegral_smul_zero_smul_infty F (g := (1 : GL (Fin 2) ℚ)) (by simp)
    simpa [Matrix.GeneralLinearGroup.geodesicIntegral_def] using h
  rw [periodMap_symbol, horient, CuspForm.Λ_eq_mellin, mellin, pow_succ', mul_assoc,
    ← integral_const_mul (I ^ j)]
  apply congrArg (I * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [resToImagAxis_of_pos _ ht', ofComplex_apply_of_im_pos (by simpa using ht')]
  simp [criticalMonomial, Complex.cpow_natCast, mul_pow, mul_assoc, mul_comm]

/-- `2πi` in the inverse comparison convention. -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * I

private lemma critical_scale (j : ℕ) :
    tatePeriod ^ (j + 1) * I ^ (j + 1) =
    (-1 : ℂ) ^ (j + 1) * (2 * Real.pi : ℂ) ^ (j + 1) := by
  rw [← mul_pow, ← mul_pow]
  unfold tatePeriod
  rw [mul_assoc, ← pow_two, I_sq, mul_comm]

private theorem completed_to_ordinary (f : Newform N k) (hk : 0 < k) (j : ℕ) :
    (2 * Real.pi : ℂ) ^ (j + 1) * Λ hk f.toCuspForm (↑j + 1) =
      (j.factorial : ℂ) * L hk f.toCuspForm (↑j + 1) := by
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [ModularForm.L, Gammaℂ_def, Gamma_nat_eq_factorial, cpow_neg,
    show (j : ℂ) + 1 = ↑(j + 1) by simp, cpow_natCast]
  field_simp

/-- Exact critical normalization. Here `w = k-2`, `d = w+1`, and the
critical integer is `j+1`. The formula includes the top value and zeros. -/
theorem prop_5_2_critical_symbol (f : Newform N k) (hk : 0 < k)
    {w j : ℕ} (hw : k = w + 2) (hj : j ≤ w) :
    tatePeriod ^ (w + 1) * periodMap ℚ (Gamma1 N) hw f.toCuspForm
        (symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ) (criticalMonomial hj)) =
      (-1 : ℂ) ^ (j + 1) * j.factorial * tatePeriod ^ (w - j) *
        L hk f.toCuspForm (↑j + 1) := by
  rw [critical_symbol_eq_completed f hk hw hj]
  have he : tatePeriod ^ (w + 1) =
      tatePeriod ^ (w - j) * tatePeriod ^ (j + 1) := by
    rw [← pow_add, show w - j + (j + 1) = w + 1 by omega]
  rw [he, mul_assoc, ← mul_assoc (tatePeriod ^ (j + 1)), critical_scale,
    mul_assoc ((-1 : ℂ) ^ (j + 1)), completed_to_ordinary]
  ring

/-! ## Comparison with algebraic period coordinates -/

theorem tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The period statement transfers to any specified period space over a
subfield, e.g. the span of the two Betti entries or either sign line.
Only the membership of the geometric symbol in that space remains to check. -/
theorem prop_5_2_critical_period_space (f : Newform N k) (hk : 0 < k)
    {w j : ℕ} (hw : k = w + 2) (hj : j ≤ w) (K : Subfield ℂ) (W : Submodule K ℂ) :
    tatePeriod ^ (w + 1) * periodMap ℚ (Gamma1 N) hw f.toCuspForm
        (symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ) (criticalMonomial hj)) ∈ W ↔
      tatePeriod ^ (w - j) * L hk f.toCuspForm (↑j + 1) ∈ W := by
  rw [prop_5_2_critical_symbol f hk hw hj, mul_assoc (_ * _)]
  let a : K := (-1) ^ (j + 1) * j.factorial
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have h : algebraMap K ℂ a = (-1 : ℂ) ^ (j + 1) * j.factorial := by simp [a]
  rw [← h, ← Algebra.smul_def]
  exact W.smul_mem_iff ha

/-- Compatibility of a nondegenerate bilinear pairing fixes the comparison
determinant up to a scalar. Rescale only the second column, preserving the
specified holomorphic vector. -/
theorem prop_5_1_normalize_determinant (K : Subfield ℂ) [IsAlgClosed K] (d : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B D : Matrix (Fin 2) (Fin 2) K)
    (hb : B.det ≠ 0) (hd : D.det ≠ 0)
    (compat : A.transpose * (algebraMap K ℂ).mapMatrix B * A =
      tatePeriod ^ d • (algebraMap K ℂ).mapMatrix D) :
    ∃ u : K, u ≠ 0 ∧
      (A.updateCol 1 (algebraMap K ℂ u • fun i => A i 1)).det = tatePeriod ^ d := by
  have he := congrArg Matrix.det compat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin, ← RingHom.map_det, ← RingHom.map_det] at he
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (B.det / D.det) (show 0 < 2 by decide)
  have hne : u ≠ 0 := fun h => div_ne_zero hb hd (by rw [← hu, h]; simp)
  have hdc : algebraMap K ℂ D.det ≠ 0 := (map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr hd
  have hs : (algebraMap K ℂ u * A.det) ^ 2 = (tatePeriod ^ d) ^ 2 := by
    rw [mul_pow, ← map_pow, hu, map_div₀, div_mul_eq_mul_div, div_eq_iff hdc]
    rw [← he]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · refine ⟨u, hne, ?_⟩
    rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, h]
  · refine ⟨-u, neg_ne_zero.mpr hne, ?_⟩
    rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, map_neg, neg_mul, h, neg_neg]

/-- Given the geometric comparison of wedge integrals, recover the exact
power in the Petersson formula on Γ₀. The alternate expression is the
determinant of the two Betti columns, with the second coordinate negated
by conjugation. The finite covering index is absorbed in the scalar. -/
theorem prop_5_2_petersson_period (f : Newform N k) (h : NoQuadraticSelfTwist f)
    (hr : ∀ n, ((qExpansion 1 f.toCuspForm).coeff n).im = 0)
    (K : Subfield ℂ) (d : ℕ) (hk : k = d + 1)
    (p m : ℂ) (c q : K) (hc : c ≠ 0) (hq : q ≠ 0)
    (compare : algebraMap K ℂ c * tatePeriod ^ (2*d) *
      f.toCuspForm.peterssonInnerCosets f.toCuspForm =
      algebraMap K ℂ q * (p * (-m) - m * p)) :
    Odd d ∧ p ≠ 0 ∧ m ≠ 0 ∧
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k,
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) g = f.toCuspForm ∧
      ∃ a : K, a ≠ 0 ∧ g.peterssonInnerCosets g =
        algebraMap K ℂ a * (tatePeriod ^ (2*d))⁻¹ * p * m := by
  obtain ⟨_, heven, _, g, hg, _, hindex⟩ := prop_5_2_real_fricke_and_norm f h hr
  have hodd : Odd d := by
    rw [Int.even_iff] at heven
    rw [Nat.odd_iff]
    omega
  let r := (Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter
  have hfn : f.toCuspForm.peterssonInnerCosets f.toCuspForm ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero _).mp f.ne_zero
  have hrc : (r : ℂ) ≠ 0 := left_ne_zero_of_mul (hindex ▸ hfn)
  have hrk : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp hrc)
  have hcc : algebraMap K ℂ c ≠ 0 := (map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr hc
  have ht : tatePeriod ^ (2*d) ≠ 0 := pow_ne_zero _ tatePeriod_ne_zero
  have hpm : p * (-m) - m * p ≠ 0 := right_ne_zero_of_mul
    (compare ▸ mul_ne_zero (mul_ne_zero hcc ht) hfn)
  refine ⟨hodd, fun h => hpm (by simp [h]), fun h => hpm (by simp [h]), g, hg,
    -2 * q / (c * r), div_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hq)
      (mul_ne_zero hc hrk), ?_⟩
  rw [hindex] at compare
  change algebraMap K ℂ c * tatePeriod ^ (2*d) * (↑r * _) = _ at compare
  rw [map_div₀, map_mul, map_mul, map_neg, map_ofNat, map_natCast]
  field_simp
  linear_combination compare

end NonPeriodsDeep

end

end
