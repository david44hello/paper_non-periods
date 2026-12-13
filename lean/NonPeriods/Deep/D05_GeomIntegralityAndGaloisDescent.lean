-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace NonPeriods

private theorem algebraic_scalar {F A : Type*} [Field F] [IsAlgClosed F]
    [CommRing A] [IsDomain A] [Algebra F A] {z : A} (h : IsAlgebraic F z) :
    z ∈ Set.range (algebraMap F A) := by
  have hd := IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible h.isIntegral)
  have he := minpoly.aeval F z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, minpoly.monic h.isIntegral |>.leadingCoeff,
    Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at he
  exact ⟨-((minpoly F z).coeff 0), (map_neg _ _).trans he.symm⟩

/-- Geometric integrality forces relative algebraic closure, in any characteristic.
After base change an algebraic element is a scalar. Project the scalar factor
linearly back to the base field to recover the original element. -/
theorem relAlgClosed_of_tensor_algClosure_isDomain (F L : Type*) [Field F] [Field L]
    [Algebra F L] [IsDomain (L ⊗[F] AlgebraicClosure F)] :
    ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L) := by
  intro x hx
  let E := AlgebraicClosure F
  let : IsDomain (E ⊗[F] L) :=
    Function.Injective.isDomain (Algebra.TensorProduct.comm F E L)
      (Algebra.TensorProduct.comm F E L).injective
  let j : L →ₐ[F] E ⊗[F] L := Algebra.TensorProduct.includeRight
  obtain ⟨a, ha⟩ := algebraic_scalar ((hx.algHom j).tower_top E)
  obtain ⟨p, hp⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have hp1 : p 1 = 1 := by
    simpa using LinearMap.congr_fun hp 1
  change a ⊗ₜ[F] (1 : L) = (1 : E) ⊗ₜ[F] x at ha
  have h := congrArg (fun u => TensorProduct.lid F L
    (TensorProduct.map p (LinearMap.id : L →ₗ[F] L) u)) ha
  exact ⟨p a, by simpa [hp1, Algebra.smul_def] using h⟩

private def shiftVars {F : Type*} [Field F] (ι : Type*) (c : F) :
    MvPolynomial ι F ≃ₐ[F] MvPolynomial ι F :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C c) (aeval fun i => X i - C c)
    (by ext; simp [algebraMap_eq]) (by ext; simp [algebraMap_eq])

/-- Translate a transcendence basis containing the given element, then extend
the resulting automorphism of the polynomial algebra to its algebraic closure. -/
theorem exists_translation {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsAlgClosed L] {z : L} (hz : Transcendental F z) (c : F) :
    ∃ σ : L ≃ₐ[F] L, σ z = z + algebraMap F L c := by
  have h : AlgebraicIndepOn F id {z} :=
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set L))).mpr hz
  obtain ⟨s, sub, hs⟩ := exists_isTranscendenceBasis_superset h
  let v : s → L := fun x => x.val
  let B := Algebra.adjoin F (Set.range v)
  let : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s F ≃ₐ[F] B := hs.1.aevalEquiv
  let t := e.symm.trans ((shiftVars s c).trans e)
  let σ := IsAlgClosure.equivOfEquiv L L t.toRingEquiv
  have he (p : MvPolynomial s F) : σ (aeval v p) = aeval v (shiftVars s c p) := by
    have hap (q : MvPolynomial s F) : algebraMap B L (e q) = aeval v q :=
      hs.1.algebraMap_aevalEquiv q
    rw [← hap, ← hap, IsAlgClosure.equivOfEquiv_algebraMap]
    simp [t]
  have hc (a : F) : σ (algebraMap F L a) = algebraMap F L a := by
    simpa only [aeval_C, show shiftVars s c (C a) = C a from (shiftVars s c).commutes a]
      using he (C a)
  refine ⟨AlgEquiv.ofRingEquiv hc, ?_⟩
  let i : s := ⟨z, sub rfl⟩
  have ht : shiftVars s c (X i) = X i + C c := aeval_X _ _
  change σ z = _
  simpa only [ht, map_add, aeval_X, aeval_C] using he (X i)

/-- Finite orbit under scalar automorphisms of an algebraically closed extension. -/
theorem scalar_of_finite_algEquiv_orbit {F L : Type*} [Field F] [Infinite F]
    [IsAlgClosed F] [Field L] [IsAlgClosed L] [Algebra F L] {z : L}
    (hz : (Set.range fun σ : L ≃ₐ[F] L => σ z).Finite) :
    z ∈ Set.range (algebraMap F L) := by
  by_cases ha : IsAlgebraic F z
  · exact algebraic_scalar ha
  have hi : Function.Injective (fun c : F => z + algebraMap F L c) :=
    fun _ _ h => (algebraMap F L).injective (add_left_cancel h)
  have hf := hz.subset (show Set.range (fun c : F => z + algebraMap F L c) ⊆ _ by
    rintro _ ⟨c, rfl⟩
    exact exists_translation ha c)
  exact False.elim (Set.infinite_univ (α := F)
    (Set.Finite.of_injOn (fun a _ => Set.mem_range_self a) hi.injOn hf))

theorem mem_of_finite_algEquiv_orbit (k : Subfield ℂ) [IsAlgClosed k] {z : ℂ}
    (h : (Set.range fun σ : ℂ ≃ₐ[k] ℂ => σ z).Finite) : z ∈ k := by
  obtain ⟨a, rfl⟩ := scalar_of_finite_algEquiv_orbit h
  exact a.property


/-! The determinant equations and their universal property. The four
coordinates of each block are indexed in row-major order. -/

namespace CoordH

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

abbrev Vars (r n : ℕ) := Option (Fin r × Fin n)
abbrev Raw (r : ℕ) := MvPolynomial (Vars r 4) K

def relation (i : Fin r) : Raw K r :=
  X (some (i, 0)) * X (some (i, 3)) - X (some (i, 1)) * X (some (i, 2)) - X none ^ d i

def relations : Ideal (Raw K r) := Ideal.span (Set.range (relation K d))
abbrev Quot := Raw K r ⧸ relations K d
def q (x : Vars r 4) : Quot K d := Ideal.Quotient.mk (relations K d) (X x)

end CoordH

/-- The coordinate algebra of block matrices of determinant `s ^ (d i)` with invertible `s`. -/
abbrev CoordH (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ) :=
  Localization.Away (CoordH.q K d none)

namespace CoordH

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

def gen (x : Vars r 4) : CoordH K d := algebraMap (Quot K d) _ (q K d x)
abbrev s := gen K d none
abbrev entry (i : Fin r) (j : Fin 4) := gen K d (some (i, j))

theorem unit_s : IsUnit (s K d) :=
  IsLocalization.Away.algebraMap_isUnit (q K d none)

theorem det_eq (i : Fin r) :
    entry K d i 0 * entry K d i 3 - entry K d i 1 * entry K d i 2 = s K d ^ d i := by
  have h : Ideal.Quotient.mk (relations K d) (relation K d i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hv := congrArg (algebraMap (Quot K d) (CoordH K d)) h
  simp only [relation, map_sub, map_mul, map_pow, map_zero, sub_eq_zero] at hv
  exact hv

variable {K d} {A : Type*} [CommRing A] [Algebra K A]

theorem hom_ext {f g : CoordH K d →ₐ[K] A}
    (hs : f (s K d) = g (s K d))
    (h : ∀ i j, f (entry K d i j) = g (entry K d i j)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (q K d none))
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  rintro (_ | ⟨i, j⟩)
  · exact hs
  · exact h i j

variable (d) (v : Vars r 4 → A) (hv : IsUnit (v none))
  (hd : ∀ i, v (some (i, 0)) * v (some (i, 3)) -
    v (some (i, 1)) * v (some (i, 2)) = v none ^ d i)

def quotientEval : Quot K d →ₐ[K] A :=
  Ideal.Quotient.liftₐ (relations K d) (aeval v) (by
    have ht : relations K d ≤ RingHom.ker (aeval v : Raw K r →ₐ[K] A) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [relation, map_sub, map_mul, map_pow, aeval_X, hd, sub_self]
    exact fun _ hx => ht hx)

theorem quotientEval_q (x : Vars r 4) :
    quotientEval (K := K) d v hd (q K d x) = v x := by
  change aeval v (X x : Raw K r) = v x
  rw [aeval_X]

/-- Evaluation in any algebra satisfying the determinant and invertibility conditions. -/
def lift : CoordH K d →ₐ[K] A :=
  IsLocalization.Away.liftAlgHom (q K d none) (f := quotientEval d v hd)
    (by rw [quotientEval_q]; exact hv)

@[simp] theorem lift_gen (x : Vars r 4) :
    lift (K := K) d v hv hd (gen K d x) = v x := by
  unfold gen lift
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact quotientEval_q d v hd x

end CoordH


namespace CoordH

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

def pivots := ∏ i, entry K d i 0
abbrev Cell := Localization.Away (pivots K d)
abbrev ChartPoly (r : ℕ) := MvPolynomial (Vars r 3) K
def scale (r : ℕ) : ChartPoly K r := X none * ∏ i, X (some (i, 0))
abbrev Chart (r : ℕ) := Localization.Away (scale K r)
def chartVar (x : Vars r 3) : Chart K r := algebraMap (ChartPoly K r) _ (X x)

theorem scale_ne_zero (r : ℕ) : scale K r ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)

theorem chart_domain (r : ℕ) : IsDomain (Chart K r) :=
  IsLocalization.Away.isDomain _ (scale_ne_zero K r)

theorem chart_ufd (r : ℕ) : UniqueFactorizationMonoid (Chart K r) :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (scale K r)) _

theorem unit_pivot (i : Fin r) : IsUnit (chartVar K (some (i, 0))) :=
  IsLocalization.Away.isUnit_of_dvd (scale K r)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)

/-- Solve the determinant equation using the invertible upper-left entry. -/
def chartValues : Vars r 4 → Chart K r
  | none => chartVar K none
  | some (i, j) =>
    ![chartVar K (some (i, 0)), chartVar K (some (i, 1)), chartVar K (some (i, 2)),
      ((unit_pivot K i).unit⁻¹).val * (chartVar K none ^ d i +
        chartVar K (some (i, 1)) * chartVar K (some (i, 2)))] j

def toChart : CoordH K d →ₐ[K] Chart K r :=
  lift d (chartValues K d)
    (by exact IsLocalization.Away.isUnit_of_dvd (scale K r) (dvd_mul_right _ _)) (by
      intro i
      change chartVar K (some (i, 0)) * (((unit_pivot K i).unit⁻¹).val *
        (chartVar K none ^ d i + chartVar K (some (i, 1)) * chartVar K (some (i, 2)))) -
          chartVar K (some (i, 1)) * chartVar K (some (i, 2)) = chartVar K none ^ d i
      rw [← mul_assoc, (unit_pivot K i).mul_val_inv, one_mul, add_sub_cancel_right])

@[simp] theorem toChart_s : toChart K d (s K d) = chartVar K none :=
  lift_gen _ _ _ _ _

@[simp] theorem toChart_entry (i : Fin r) (j : Fin 3) :
    toChart K d (entry K d i j.castSucc) = chartVar K (some (i, j)) := by
  unfold toChart entry
  erw [lift_gen]
  fin_cases j <;> rfl

def openChart : Cell K d →ₐ[K] Chart K r :=
  IsLocalization.Away.liftAlgHom (pivots K d) (f := toChart K d) (by
    unfold pivots
    rw [map_prod]
    have hj (i : Fin r) : toChart K d (entry K d i 0) = chartVar K (some (i, 0)) :=
      toChart_entry K d i 0
    simp only [hj, chartVar]
    rw [← map_prod]
    exact IsLocalization.Away.isUnit_of_dvd (scale K r) (dvd_mul_left _ _))

def inc : CoordH K d →ₐ[K] Cell K d := IsScalarTower.toAlgHom K _ _

@[simp] theorem openChart_inc (x : CoordH K d) :
    openChart K d (inc K d x) = toChart K d x := by
  unfold openChart
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ _ _

def keep : Vars r 3 → Cell K d
  | none => inc K d (s K d)
  | some (i, j) => inc K d (entry K d i j.castSucc)

def closeChart : Chart K r →ₐ[K] Cell K d :=
  IsLocalization.Away.liftAlgHom (scale K r) (f := aeval (keep K d)) (by
    simp only [scale, map_mul, map_prod, aeval_X, keep]
    rw [← map_prod]
    exact ((unit_s K d).map (inc K d)).mul
      (IsLocalization.Away.algebraMap_isUnit (pivots K d)))

@[simp] theorem closeChart_var (x : Vars r 3) :
    closeChart K d (chartVar K x) = keep K d x := by
  unfold closeChart chartVar
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact aeval_X _ _

theorem open_close : (openChart K d).comp (closeChart K d) = AlgHom.id K _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (scale K r))
  apply MvPolynomial.algHom_ext
  intro x
  change openChart K d (closeChart K d (chartVar K x)) = chartVar K x
  rw [closeChart_var]
  rcases x with _ | ⟨i, j⟩ <;> simp [keep]

theorem close_open : (closeChart K d).comp (openChart K d) = AlgHom.id K _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (pivots K d))
  let f := (closeChart K d).comp (toChart K d)
  have hs : f (s K d) = inc K d (s K d) := by simp [f, keep]
  have hj (i : Fin r) (j : Fin 3) :
      f (entry K d i j.castSucc) = inc K d (entry K d i j.castSucc) := by simp [f, keep]
  have hf : f = inc K d := by
    apply hom_ext hs
    intro i j
    refine Fin.lastCases ?_ (fun j => hj i j) j
    have hu : IsUnit (inc K d (entry K d i 0)) :=
      IsLocalization.Away.isUnit_of_dvd (pivots K d)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    apply hu.mul_left_cancel
    have h := congrArg f (det_eq K d i)
    have h' := congrArg (inc K d) (det_eq K d i)
    simp only [map_sub, map_mul, map_pow, hs] at h h'
    rw [show f (entry K d i 0) = _ from hj i 0, show f (entry K d i 1) = _ from hj i 1,
      show f (entry K d i 2) = _ from hj i 2] at h
    exact sub_left_inj.mp (h.trans h'.symm)
  apply AlgHom.ext
  intro x
  change closeChart K d (openChart K d (inc K d x)) = inc K d x
  rw [openChart_inc]
  exact DFunLike.congr_fun hf x

end CoordH

/-- Inverting all pivots eliminates exactly the bottom-right entries. -/
def coordH_ufd_cell_equiv (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ) :
    CoordH.Cell K d ≃ₐ[K] CoordH.Chart K r :=
  AlgEquiv.ofAlgHom (CoordH.openChart K d) (CoordH.closeChart K d)
    (CoordH.open_close K d) (CoordH.close_open K d)


namespace CoordH

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

/-- Add a polynomial multiple of the second row to the first in every block. -/
def shearValues : Vars r 4 → Polynomial (CoordH K d)
  | none => Polynomial.C (s K d)
  | some (i, j) =>
    ![Polynomial.C (entry K d i 0) + Polynomial.C (entry K d i 2) * Polynomial.X,
      Polynomial.C (entry K d i 1) + Polynomial.C (entry K d i 3) * Polynomial.X,
      Polynomial.C (entry K d i 2), Polynomial.C (entry K d i 3)] j

def shear : CoordH K d →ₐ[K] Polynomial (CoordH K d) :=
  lift d (shearValues K d) (by exact (unit_s K d).map Polynomial.C) (by
    intro i
    have h := congrArg Polynomial.C (det_eq K d i)
    simp only [map_sub, map_mul, map_pow] at h
    simp [shearValues]
    linear_combination h)

theorem shear_injective : Function.Injective (shear K d) := by
  let e := (Polynomial.aeval (R := CoordH K d) (0 : CoordH K d)).restrictScalars K
  have h (x : Vars r 4) : e (shear K d (gen K d x)) = gen K d x := by
    unfold shear
    erw [lift_gen]
    change Polynomial.eval 0 (shearValues K d x) = _
    rcases x with _ | ⟨i,j⟩
    · exact Polynomial.eval_C
    · fin_cases j <;> simp [shearValues, entry]
  have hl : e.comp (shear K d) = AlgHom.id K _ := hom_ext (h none) fun i j => h (some (i,j))
  exact Function.LeftInverse.injective (g := e) fun x => DFunLike.congr_fun hl x

/-- Each pivot is regular even before localization. By McCoy's theorem it
suffices to test constant annihilators after the injective shear. Such an
annihilator kills a whole column and hence the invertible determinant. -/
theorem pivot_regular (i : Fin r) : entry K d i 0 ∈ nonZeroDivisors (CoordH K d) := by
  have hm : shear K d (entry K d i 0) ∈ nonZeroDivisors (Polynomial (CoordH K d)) := by
    apply Polynomial.mem_nonZeroDivisors_iff.mpr
    intro a ha
    unfold shear entry at ha
    erw [lift_gen] at ha
    change a • (Polynomial.C (entry K d i 0) + Polynomial.C (entry K d i 2) * Polynomial.X) = 0 at ha
    have ha0 : a * entry K d i 0 = 0 := by
      simpa using congrArg (fun p => Polynomial.coeff p 0) ha
    have ha1 : a * entry K d i 2 = 0 := by
      simpa using congrArg (fun p => Polynomial.coeff p 1) ha
    apply ((unit_s K d).pow (d i)).mul_right_cancel
    rw [← det_eq K d i, mul_sub, ← mul_assoc, ha0, zero_mul, mul_comm (entry K d i 1),
      ← mul_assoc, ha1, zero_mul, sub_zero, zero_mul]
  exact mem_nonZeroDivisors_iff_right.mpr fun x hx => shear_injective K d
    (by rw [map_zero, ← mul_right_mem_nonZeroDivisors_eq_zero_iff hm, ← map_mul, hx, map_zero])

theorem toChart_injective : Function.Injective (toChart K d) := by
  have hi : Function.Injective (inc K d) :=
    IsLocalization.injective (M := Submonoid.powers (pivots K d)) (Cell K d)
      (Submonoid.powers_le.mpr (by
        unfold pivots
        apply Submonoid.prod_mem
        exact fun i _ => pivot_regular K d i))
  intro x y h
  apply hi
  apply (coordH_ufd_cell_equiv K d).injective
  change openChart K d _ = openChart K d _
  rwa [openChart_inc, openChart_inc]

theorem domain : IsDomain (CoordH K d) := by
  let := chart_domain K r
  exact Function.Injective.isDomain (toChart K d) (toChart_injective K d)

end CoordH


/-! Scalar descent in a rational function field. We clear the Laurent
monomials first, and normalize in the ordinary polynomial ring. This avoids
the extra monomial units of the Laurent polynomial ring. -/

namespace ScalarDescent

variable {ι : Type*}

abbrev RatFunField (ι : Type*) := FractionRing (MvPolynomial ι ℂ)
abbrev embed (ι : Type*) := algebraMap (MvPolynomial ι ℂ) (RatFunField ι)

theorem embed_ne_zero {a : MvPolynomial ι ℂ} (ha : a ≠ 0) : embed ι a ≠ 0 :=
  fun h => ha (IsFractionRing.injective _ (RatFunField ι) (h.trans (map_zero _).symm))

theorem exists_normalized (x : RatFunField ι) :
    ∃ (a b : MvPolynomial ι ℂ) (m : ι →₀ ℕ), IsRelPrime a b ∧ b.coeff m = 1 ∧
      embed ι a / embed ι b = x := by
  obtain ⟨a, ⟨b, hb⟩, h, hx⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial ι ℂ) x
  rw [IsFractionRing.mk'_eq_div] at hx
  have h0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨m, hm⟩ : ∃ m, b.coeff m ≠ 0 := by
    by_contra! hn
    apply h0
    ext n
    simp [hn]
  let u := C (σ := ι) (b.coeff m)⁻¹
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr (inv_ne_zero hm)).map C
  refine ⟨u * a, u * b, m, (isRelPrime_mul_unit_left hu).mpr h, ?_, ?_⟩
  · rw [coeff_C_mul, inv_mul_cancel₀ hm]
  · rw [map_mul, map_mul, mul_div_mul_left _ _ (embed_ne_zero hu.ne_zero)]
    exact hx

theorem normalized_unique {a b a' b' : MvPolynomial ι ℂ} {m : ι →₀ ℕ}
    (h : IsRelPrime a b) (h' : IsRelPrime a' b') (hb : b.coeff m = 1)
    (hb' : b'.coeff m = 1)
    (he : embed ι a / embed ι b = embed ι a' / embed ι b') :
    a = a' ∧ b = b' := by
  have nb : b ≠ 0 := fun e => by simp [e] at hb
  have nb' : b' ≠ 0 := fun e => by simp [e] at hb'
  have eq : a * b' = a' * b := by
    apply IsFractionRing.injective _ (RatFunField ι)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (embed_ne_zero nb) (embed_ne_zero nb')).mp he
  have hbb : Associated b b' := associated_of_dvd_dvd
    (h.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ _))
    (h'.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _))
  obtain ⟨u, hu⟩ := hbb
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hc, mul_comm] at hu
  have hc1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff m) hu
  simp only [coeff_C_mul, hb, hb', mul_one] at hc1
  rw [hc1, C_1, one_mul] at hu
  rw [hu] at eq
  exact ⟨mul_right_cancel₀ nb' eq, hu⟩

variable {k : Subfield ℂ}

def act (ι : Type*) (σ : ℂ ≃ₐ[k] ℂ) : RatFunField ι ≃+* RatFunField ι :=
  IsFractionRing.ringEquivOfRingEquiv (mapEquiv ι σ.toRingEquiv)

theorem act_embed (σ : ℂ ≃ₐ[k] ℂ) (p : MvPolynomial ι ℂ) :
    act ι σ (embed ι p) = embed ι (mapEquiv ι σ.toRingEquiv p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem coeff_act (σ : ℂ ≃ₐ[k] ℂ) (p : MvPolynomial ι ℂ) (m : ι →₀ ℕ) :
    (mapEquiv ι σ.toRingEquiv p).coeff m = σ (p.coeff m) :=
  coeff_map _ _ _

private theorem reduced_act (e : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ)
    {a b : MvPolynomial ι ℂ} (h : IsRelPrime a b) : IsRelPrime (e a) (e b) := by
  intro p ha hb
  have h' : IsUnit (e.symm p) := h (by simpa using map_dvd e.symm ha)
    (by simpa using map_dvd e.symm hb)
  simpa using h'.map e

theorem finite_range_factor {α β γ : Type*} [Nonempty γ] {f : α → β} {g : α → γ}
    (hf : (Set.range f).Finite) (hg : ∀ i j, f i = f j → g i = g j) :
    (Set.range g).Finite := by
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff (f := f) g).mp (fun _ _ => hg _ _)
  rw [he, Set.range_comp]
  exact hf.image e

/-- For a normalized coprime pair the scalar orbit of each coefficient
is an image of the orbit of the rational function. -/
theorem coeff_orbits {a b : MvPolynomial ι ℂ} {m : ι →₀ ℕ} (h : IsRelPrime a b)
    (hb : b.coeff m = 1)
    (hf : (Set.range fun σ : ℂ ≃ₐ[k] ℂ => act ι σ (embed ι a / embed ι b)).Finite) :
    ∀ n, (Set.range fun σ : ℂ ≃ₐ[k] ℂ => σ (a.coeff n)).Finite ∧
      (Set.range fun σ : ℂ ≃ₐ[k] ℂ => σ (b.coeff n)).Finite := by
  intro n
  have heq (σ τ : ℂ ≃ₐ[k] ℂ)
      (he : act ι σ (embed ι a / embed ι b) = act ι τ (embed ι a / embed ι b)) :
      σ (a.coeff n) = τ (a.coeff n) ∧ σ (b.coeff n) = τ (b.coeff n) := by
    simp only [map_div₀, act_embed] at he
    obtain ⟨ha, hb'⟩ := normalized_unique (m := m) (reduced_act _ h) (reduced_act _ h)
      (by rw [coeff_act, hb, map_one]) (by rw [coeff_act, hb, map_one]) he
    simp only [← coeff_act, ha, hb', and_self]
  exact ⟨finite_range_factor hf fun σ τ e => (heq σ τ e).1,
    finite_range_factor hf fun σ τ e => (heq σ τ e).2⟩

end ScalarDescent


namespace CoordH

open ScalarDescent

abbrev FunctionField (r : ℕ) := RatFunField (Vars r 3)

variable (K : Type*) [Field K] [Algebra K ℂ] {r : ℕ} (d : Fin r → ℕ)

/-- The common ambient field uses the three free entries on each block. -/
def onPolys (r : ℕ) : ChartPoly K r →+* FunctionField r :=
  (embed _).comp (MvPolynomial.map (algebraMap K ℂ))

theorem onPolys_injective (r : ℕ) : Function.Injective (onPolys K r) :=
  (IsFractionRing.injective _ _).comp (map_injective _ (algebraMap K ℂ).injective)

def onChart (r : ℕ) : Chart K r →+* FunctionField r :=
  IsLocalization.Away.lift (scale K r) (g := onPolys K r)
    (isUnit_iff_ne_zero.mpr (fun h => scale_ne_zero K r
      (onPolys_injective K r (h.trans (map_zero _).symm))))

theorem onChart_poly (p : ChartPoly K r) :
    onChart K r (algebraMap (ChartPoly K r) _ p) = onPolys K r p :=
  IsLocalization.Away.lift_eq _ _ _

theorem onChart_injective (r : ℕ) : Function.Injective (onChart K r) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (scale K r))]
  intro x y
  refine ⟨congrArg _, ?_⟩
  rw [onChart_poly, onChart_poly]
  exact fun h => congrArg _ (onPolys_injective K r h)

def value : CoordH K d →+* FunctionField r :=
  (onChart K r).comp (toChart K d).toRingHom

theorem value_injective : Function.Injective (value K d) :=
  (onChart_injective K r).comp (toChart_injective K d)

theorem value_s : value K d (s K d) = embed _ (X none) := by
  change onChart K r (toChart K d (s K d)) = _
  rw [toChart_s, chartVar, onChart_poly]
  simp [onPolys]

theorem value_entry (i : Fin r) (j : Fin 3) :
    value K d (entry K d i j.castSucc) = embed _ (X (some (i, j))) := by
  change onChart K r (toChart K d (entry K d i j.castSucc)) = _
  rw [toChart_entry, chartVar, onChart_poly]
  simp [onPolys]

theorem value_scalar (a : K) :
    value K d (algebraMap K _ a) = embed _ (C (algebraMap K ℂ a)) := by
  change onChart K r (toChart K d (algebraMap K _ a)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K (ChartPoly K r) (Chart K r),
    onChart_poly]
  simp [onPolys, algebraMap_eq]

def free : Vars r 3 → CoordH K d
  | none => s K d
  | some (i, j) => entry K d i j.castSucc

theorem value_free_poly (p : ChartPoly K r) :
    value K d (aeval (free K d) p) = onPolys K r p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, value_scalar]; simp [onPolys]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p x hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X]
    rcases x with _ | ⟨i,j⟩ <;> simp [free, value_s, value_entry, onPolys]

variable {K} (k : Subfield ℂ)

theorem act_value (σ : ℂ ≃ₐ[k] ℂ) (x : CoordH k d) :
    act _ σ (value k d x) = value k d x := by
  have he : (act (Vars r 3) σ).toRingHom.comp (onChart k r) = onChart k r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (scale k r))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, onChart_poly]
    change act _ σ (onPolys k r p) = onPolys k r p
    rw [onPolys, RingHom.comp_apply, act_embed]
    congr 1
    ext m
    rw [coeff_act, coeff_map, σ.commutes]
  exact DFunLike.congr_fun he (toChart k d x)

/-- A nonzero equation over the original coordinate ring cuts out a finite
orbit. Injectivity on the open cell keeps the equation nonzero. -/
theorem finite_orbit {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0)
    {x : FunctionField r} (hx : (Q.map (value k d)).eval x = 0) :
    (Set.range fun σ : ℂ ≃ₐ[k] ℂ => act _ σ x).Finite ∧
      (Set.range fun σ : ℂ ≃ₐ[k] ℂ => act _ σ x).ncard ≤ Q.natDegree := by
  classical
  let p := Q.map (value k d)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (value_injective k d)).mpr hQ
  have hsub : (Set.range fun σ : ℂ ≃ₐ[k] ℂ => act _ σ x) ⊆ p.roots.toFinset := by
    rintro _ ⟨σ, rfl⟩
    have hs : (act (Vars r 3) σ).toRingHom.comp (value k d) = value k d :=
      RingHom.ext (act_value d k σ)
    have he := Polynomial.eval_map_apply (p := p) (act _ σ).toRingHom x
    unfold p at he
    rw [Polynomial.map_map, hs, hx, map_zero] at he
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he)
  refine ⟨p.roots.toFinset.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans Polynomial.natDegree_map_le)

end CoordH

open ScalarDescent

/-- A reduced fraction normalized at any specified denominator monomial
has all coefficients in the base field if algebraic over the coordinate ring. -/
theorem ufd_galois_scalar_descent {k : Subfield ℂ} [IsAlgClosed k]
    {r : ℕ} {d : Fin r → ℕ} {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0)
    {a b : CoordH.ChartPoly ℂ r} {m : CoordH.Vars r 3 →₀ ℕ}
    (hab : IsRelPrime a b) (hb : b.coeff m = 1)
    (hx : (Q.map (CoordH.value k d)).eval (embed _ a / embed _ b) = 0) :
    ∀ n, a.coeff n ∈ k ∧ b.coeff n ∈ k := by
  intro n
  obtain ⟨ha, hb'⟩ := coeff_orbits hab hb (CoordH.finite_orbit d k hQ hx).1 n
  exact ⟨mem_of_finite_algEquiv_orbit k ha, mem_of_finite_algEquiv_orbit k hb'⟩

namespace CoordH

variable {k : Subfield ℂ} [IsAlgClosed k] {r : ℕ} {d : Fin r → ℕ}

/-- Rational scalar descent into the field of fractions of the coordinate algebra. -/
theorem rational_descent {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0)
    {x : FunctionField r} (hx : (Q.map (value k d)).eval x = 0) :
    ∃ a b : CoordH k d, b ≠ 0 ∧ value k d a / value k d b = x := by
  obtain ⟨a, b, m, h, hb, he⟩ := exists_normalized x
  rw [← he] at hx
  have hc := ufd_galois_scalar_descent hQ h hb hx
  have descend (p : ChartPoly ℂ r) (hp : ∀ n, p.coeff n ∈ k) :
      ∃ u : ChartPoly k r, MvPolynomial.map (algebraMap k ℂ) u = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hmem
    obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hmem
    exact ⟨⟨_, hp n⟩, rfl⟩
  obtain ⟨u, hu⟩ := descend a fun n => (hc n).1
  obtain ⟨v, hv⟩ := descend b fun n => (hc n).2
  have hden : value k d (aeval (free k d) v) = embed _ b := by
    rw [value_free_poly, onPolys, RingHom.comp_apply, hv]
  refine ⟨aeval (free k d) u, aeval (free k d) v, ?_, ?_⟩
  · intro hv0
    rw [hv0, map_zero] at hden
    exact embed_ne_zero (fun h0 : b = 0 => by simp [h0] at hb) hden.symm
  · rw [hden, value_free_poly, onPolys, RingHom.comp_apply, hu, he]

end CoordH


namespace CoordH

variable {r : ℕ} (k : Subfield ℂ) (d : Fin r → ℕ)

theorem value_gen_base (x : Vars r 4) :
    value ℂ d (gen ℂ d x) = value k d (gen k d x) := by
  rcases x with _ | ⟨i,j⟩
  · exact (value_s ℂ d).trans (value_s k d).symm
  change value ℂ d (entry ℂ d i j) = value k d (entry k d i j)
  refine Fin.lastCases ?_ (fun j => (value_entry ℂ d i j).trans (value_entry k d i j).symm) j
  have he (j : Fin 3) : value ℂ d (entry ℂ d i j.castSucc) = value k d (entry k d i j.castSucc) :=
    (value_entry ℂ d i j).trans (value_entry k d i j).symm
  have h := congrArg (value ℂ d) (det_eq ℂ d i)
  have h' := congrArg (value k d) (det_eq k d i)
  simp only [map_sub, map_mul, map_pow, value_s] at h h'
  rw [show value ℂ d (entry ℂ d i 0) = _ from he 0, show value ℂ d (entry ℂ d i 1) = _ from he 1,
    show value ℂ d (entry ℂ d i 2) = _ from he 2] at h
  have hn : value k d (entry k d i 0) ≠ 0 := by
    rw [show value k d (entry k d i 0) = _ from value_entry k d i 0]
    exact embed_ne_zero (X_ne_zero _)
  exact mul_left_cancel₀ hn (sub_left_inj.mp (h.trans h'.symm))

theorem complex_scalar (r : ℕ) (c : ℂ) :
    algebraMap ℂ (FunctionField r) c = embed _ (C c) := by
  rw [IsScalarTower.algebraMap_apply ℂ (ChartPoly ℂ r) (FunctionField r)]
  rfl

private theorem span_mul_base {x : FunctionField r}
    (hx : x ∈ Submodule.span ℂ (Set.range (value k d))) (b : CoordH k d) :
    x * value k d b ∈ Submodule.span ℂ (Set.range (value k d)) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c, rfl⟩ := ha
    rw [← map_mul]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- Regular functions over the extension field are linear combinations of
regular functions over the base. -/
theorem regular_span (z : CoordH ℂ d) :
    value ℂ d z ∈ Submodule.span ℂ (Set.range (value k d)) := by
  let S := Submodule.span ℂ (Set.range (value k d))
  let π := (IsScalarTower.toAlgHom ℂ (Quot ℂ d) (CoordH ℂ d)).comp
    (Ideal.Quotient.mkₐ ℂ (relations ℂ d))
  have hp (p : Raw ℂ r) : value ℂ d (π p) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, AlgHom.commutes, value_scalar, Algebra.algebraMap_self_apply,
        ← complex_scalar, ← mul_one (algebraMap ℂ (FunctionField r) a), ← Algebra.smul_def]
      exact S.smul_mem _ (Submodule.subset_span ⟨1, map_one _⟩)
    | add p q hp hq => rw [map_add, map_add]; exact S.add_mem hp hq
    | mul_X p x hp =>
      rw [map_mul, map_mul, show π (X x) = gen ℂ d x from rfl, value_gen_base k]
      exact span_mul_base k d hp _
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (q ℂ d none) z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change z * s ℂ d ^ n = π p at ha
  let u := ((unit_s k d).unit⁻¹).val
  have hc : value ℂ d (s ℂ d) * value k d u = 1 := by
    rw [show value ℂ d (s ℂ d) = _ from value_gen_base k d none, ← map_mul,
      (unit_s k d).mul_val_inv, map_one]
  have ht := span_mul_base k d (hp p) (u ^ n)
  rwa [← ha, map_mul, map_pow, map_pow, mul_assoc, ← mul_pow, hc, one_pow, mul_one] at ht

theorem act_smul (σ : ℂ ≃ₐ[k] ℂ) (c : ℂ) (x : FunctionField r) :
    act _ σ (c • x) = σ c • act _ σ x := by
  rw [Algebra.smul_def, Algebra.smul_def, complex_scalar, complex_scalar, map_mul,
    act_embed, mapEquiv_apply, MvPolynomial.map_C]
  rfl

/-- Scalar descent for a function already regular over the extension field.
Choose a basis from the spanning regular functions. Its vectors are fixed
by scalar automorphisms, so each coordinate has finite orbit. -/
theorem regular_descent [IsAlgClosed k] {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0)
    (z : CoordH ℂ d) (hx : (Q.map (value k d)).eval (value ℂ d z) = 0) :
    ∃ a : CoordH k d, value k d a = value ℂ d z := by
  classical
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range (value k d))
  have hr := regular_span k d z
  rw [← hspan] at hr
  obtain ⟨l, hl, he⟩ := Submodule.mem_span_set.mp hr
  have hs (σ : ℂ ≃ₐ[k] ℂ) :
      ∑ i ∈ l.support, σ (l i) • i = act _ σ (value ℂ d z) := by
    rw [← he, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hfix : act _ σ i = i := by
      obtain ⟨a, ha⟩ := hsub (hl hi)
      rw [← ha, act_value]
    rw [act_smul, hfix]
  have hc (i) (hi : i ∈ l.support) : l i ∈ k := by
    apply mem_of_finite_algEquiv_orbit k
    refine finite_range_factor (finite_orbit d k hQ hx).1 ?_
    intro σ τ hστ
    have ht : LinearIndepOn ℂ id (l.support : Set (FunctionField r)) :=
      (show LinearIndepOn ℂ id s from hli).mono hl
    exact linearIndepOn_finset_iffₛ.mp ht (fun i => σ (l i)) (fun i => τ (l i))
      ((hs σ).trans (hστ.trans (hs τ).symm)) i hi
  rw [← he, Finsupp.sum]
  change _ ∈ (value k d).range
  apply Subring.sum_mem
  intro i hi
  obtain ⟨a, rfl⟩ := hsub (hl hi)
  let c : k := ⟨_, hc _ hi⟩
  exact ⟨algebraMap k (CoordH k d) c * a, by
    rw [map_mul, value_scalar, Algebra.smul_def, complex_scalar]
    rfl⟩

end CoordH

namespace CoordH

variable {r : ℕ} {k : Subfield ℂ} [IsAlgClosed k] {d : Fin r → ℕ}

/-- The function field is generated by fractions of regular functions. -/
theorem fraction_presentation (d : Fin r → ℕ) (x : FunctionField r) :
    ∃ a b : CoordH ℂ d, b ≠ 0 ∧ value ℂ d a / value ℂ d b = x := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (ChartPoly ℂ r) x
  have hv (p : ChartPoly ℂ r) : value ℂ d (aeval (free ℂ d) p) = embed _ p := by
    rw [value_free_poly, onPolys, RingHom.comp_apply]
    simp [MvPolynomial.map_id]
  refine ⟨aeval (free ℂ d) a, aeval (free ℂ d) b, ?_, by rw [hv, hv]; exact he⟩
  intro h
  apply embed_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  rw [← hv, h, map_zero]

/-- Combine geometric integrality and scalar descent. The polynomial is
evaluated after pullback to an arbitrary geometrically integral extension. -/
theorem pullback_descent {L : Type*} [Field L] [Algebra (FunctionField r) L]
    [IsDomain (L ⊗[FunctionField r] AlgebraicClosure (FunctionField r))]
    {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0) {z : L}
    (hz : (Q.map ((algebraMap (FunctionField r) L).comp (value k d))).eval z = 0) :
    ∃! x : FunctionField r, algebraMap (FunctionField r) L x = z ∧
      (Q.map (value k d)).eval x = 0 ∧
      ∃ a b : CoordH k d, b ≠ 0 ∧ value k d a / value k d b = x := by
  have halg : IsAlgebraic (FunctionField r) z :=
    ⟨Q.map (value k d), (Polynomial.map_ne_zero_iff (value_injective k d)).mpr hQ,
      by rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]; exact hz⟩
  obtain ⟨x, rfl⟩ := relAlgClosed_of_tensor_algClosure_isDomain _ L z halg
  have hx : (Q.map (value k d)).eval x = 0 := by
    rw [← Polynomial.map_map, Polynomial.eval_map_apply] at hz
    exact (algebraMap _ L).injective (hz.trans (map_zero _).symm)
  exact ⟨x, ⟨rfl, hx, rational_descent hQ hx⟩, fun _ h => (algebraMap _ L).injective h.1⟩

/-- Regularity after faithfully flat pullback means that the numerator
is divisible by the denominator upstairs. Contract this principal ideal
and descend the resulting regular function to the base field. -/
theorem regular_of_pullback {B : Type*} [CommRing B] [Algebra (CoordH ℂ d) B]
    [Module.FaithfullyFlat (CoordH ℂ d) B] {Q : Polynomial (CoordH k d)} (hQ : Q ≠ 0)
    {x : FunctionField r} (hx : (Q.map (value k d)).eval x = 0)
    {a b : CoordH ℂ d} (hb : b ≠ 0) (he : value ℂ d a / value ℂ d b = x)
    (hreg : algebraMap (CoordH ℂ d) B b ∣ algebraMap (CoordH ℂ d) B a) :
    ∃ c : CoordH k d, value k d c = x := by
  have hd : b ∣ a := by
    rw [← Ideal.mem_span_singleton,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b}),
      Ideal.mem_comap, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
    exact hreg
  obtain ⟨c, rfl⟩ := hd
  have hn : value ℂ d b ≠ 0 := fun h => hb (value_injective ℂ d (h.trans (map_zero _).symm))
  rw [map_mul, mul_div_cancel_left₀ _ hn] at he
  rw [← he] at hx ⊢
  exact regular_descent k d hQ c hx

end CoordH

end NonPeriods
