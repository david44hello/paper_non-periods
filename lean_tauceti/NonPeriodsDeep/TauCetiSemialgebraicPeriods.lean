-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Countable.Defs

/-!
# Concrete Semialgebraic Periods, Wan Volume Degree, and Lemmas 3.1 & 4.2 via `TauCeti`

This module formalizes four unconditional bridges connecting the Kontsevich–Zagier / Wan
semialgebraic period framework directly to `TauCeti`'s
real-algebraic geometry (`CAD.Existence`, `Semialgebraic.{Basic,Formula,Function,Image,
QuantifierElimination}`) and smooth tubular-neighborhood (`TubularNeighborhood.{Basic,Euclidean}`)
libraries:

1. **Concrete semialgebraic effective periods, Wan volume degree, and Viu-Sos subtraction:**
   - `IsRatSemialgebraic`: `ℚ`-semialgebraic subsets of `σ → ℝ` (real points cut out by
     polynomials with rational coefficients — avoiding real-parameter collapse of `[0, x]` to
     degree 1 — proved `⊆ TauCeti.IsSemialgebraic`, Borel-measurable, and countable on `Fin d → ℝ`).
   - `HasRealSingleVolDeg d r`: realization of `|r|` as the Lebesgue volume of a *single*
     finite-volume `ℚ`-semialgebraic set `S ⊆ ℝ^d` of positive dimension `0 < d` (`volume S =
     ENNReal.ofReal |r|`, allowing unbounded or bounded finite-volume sets), defining the
     concrete real and complex effective period sets `RealEffectiveSemialgebraicPeriods` (`⊆ ℝ`)
     and `EffectiveSemialgebraicPeriods` (`⊆ ℂ`) (both proved countable, yielding uncountably
     many non-periods).
   - `wanRealSemialgDeg : ℝ → ℕ` (`0` at `r = 0`, otherwise the least positive dimension `d ≥ 1`
     of a single finite-volume `ℚ`-semialgebraic set in `ℝ^d` of volume `|r|`) and
     `wanSemialgDeg z := max (wanRealSemialgDeg z.re) (wanRealSemialgDeg z.im)` (matching the
     exact single-volume `max` convention, with `wanSemialgDeg 0 = 0`, `wanSemialgDeg 1 = 1`,
     `wanSemialgDeg Complex.I = 1`, and `wanSemialgDeg (q : ℂ) = 1` for all nonzero `q : ℚ`).
   - Auxiliary bounded signed-difference model `SignedRealSemialgebraicPeriods` /
     `SignedSemialgebraicPeriods` (proved to form countable subrings
     `signedRealSemialgebraicPeriodsSubring` and `signedSemialgebraicPeriodsSubring`), together
     with `ratSemialgebraic_viu_sos_subtraction`: Viu-Sos dyadic cube subtraction in `ℝ^D`
     (`0 < D`) proving that for any two bounded `ℚ`-semialgebraic sets `A, B ⊆ ℝ^D` with null
     frontiers, the signed difference `(volume A).toReal - (volume B).toReal` is realized as the
     absolute volume of a *single* bounded `ℚ`-semialgebraic set `C ⊆ ℝ^D`.

2. **Explicit `π^n` volume region (`piPowRegion` / `piPowRegionVec`):**
   - Proves unconditionally that `piPowRegionVec n ⊂ ℝ^{n+1}` is `ℚ`-semialgebraic (hence
     `TauCeti.IsSemialgebraic`), compact, and has exact Lebesgue volume
     `ENNReal.ofReal (Real.pi ^ n)`, establishing
     `((Real.pi ^ n : ℝ) : ℂ) ∈ EffectiveSemialgebraicPeriods` and
     `wanSemialgDeg ((Real.pi ^ n : ℝ) : ℂ) ≤ n + 1`.

3. **Lemma 3.1 (two separate statements: semialgebraic projection + Tonelli, AND semialgebraicity
   of the fiber-length function via CAD):**
   - `lemma_3_1_semialgebraic_projection_tonelli` (and `lemma_3_1_semialgebraic_block_projection_tonelli`):
     uses `TauCeti`'s unconditional Tarski–Seidenberg instance `HasSemialgebraicProjections ℝ`
     (`CAD.Existence`) + `QuantifierElimination` to project any bounded `TauCeti.IsSemialgebraic`
     set `S ⊆ ℝ^{m+1}` to a bounded quantifier-free-definable semialgebraic base `B = Fin.tail '' S`
     with exact Tonelli reduction `∫ x in B, semialgFiberLengthReal S x = (volume S).toReal`.
   - `isSemialgebraicMap_semialgFiberLengthReal`: uses `TauCeti.exists_isCAD_signInvariant`
     (`CAD.Existence` + `CAD.Basic` + `Stack.Basic`) directly to prove that the fiber-length
     function `x ↦ volume {y | Fin.cons y x ∈ S}` *itself* is a `TauCeti.IsSemialgebraicMap`
     (with quantifier-free-definable graph over `ℝ^m`).

4. **Lemma 4.2 (nearest-point projection semialgebraicity & tubular neighborhood):**
   - Eliminates the universal quantifier in the squared-distance minimization condition
     `x ∈ M ∧ ∀ z ∈ M, ∑ (y_i - x_i)^2 ≤ ∑ (y_i - z_i)^2` via `TauCeti`'s `QuantifierElimination`
     and `HasSemialgebraicProjections ℝ`, proving `nearestPointRel M`, `uniqueNearestLocus M`,
     and `tubularEpsNbhd M ε` are `TauCeti.IsSemialgebraic` and quantifier-free definable, and
     that any nearest-point selector on a semialgebraic subset of `uniqueNearestLocus M` is
     `TauCeti.IsSemialgebraicOn`.
   - Connects directly to `TauCeti.exists_isOpenEmbedding_normalTube` and
     `TauCeti.exists_isTubularNeighborhood_normalBundle`: for any compact boundaryless `C²`
     embedded submanifold `f : M → EuclideanSpace ℝ (Fin n)`, first-variation orthogonality
     implies that every point within the tubular radius `ε > 0` has a unique global nearest point
     on `range f` realized by the tubular normal-bundle projection; when `range f` is
     `TauCeti.IsSemialgebraic`, the open `ε`-tubular neighborhood and its nearest-point retraction
     are concretely semialgebraic (`IsSemialgebraicOn`) and quantifier-free definable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric MvPolynomial TauCeti FirstOrder FirstOrder.Language
open scoped BigOperators ENNReal Topology Manifold ContDiff InnerProductSpace

namespace NonPeriodsDeep

/-! ## 0. Real Ordered-Ring First-Order Structure & Measurability of Semialgebraic Sets -/

/-- Standard ordered-ring first-order structure on `ℝ` for `TauCeti.QuantifierElimination`. -/
local instance instRealCompatibleRing : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

local instance instRealOrderStructure : FirstOrder.Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

local instance instRealOrderedStructure :
    (Language.ring.sum Language.order).OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

/-- Evaluation of a real multivariate polynomial is continuous on any coordinate space `σ → ℝ`. -/
theorem continuous_mvPolynomial_eval {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval x p) := by
  classical
  have := Fintype.ofFinite σ
  have heq : (fun x : σ → ℝ => MvPolynomial.eval x p) =
      fun x => ∑ d ∈ p.support, p.coeff d * ∏ i : σ, (x i) ^ (d i) := by
    funext x
    rw [MvPolynomial.eval_eq']
  rw [heq]
  refine continuous_finsetSum _ fun d _ => ?_
  refine continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply i).pow (d i)

/-- Every `TauCeti.IsSemialgebraic` subset of `σ → ℝ` (for finite `σ`) is Borel-measurable. -/
theorem isSemialgebraic_measurableSet {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : MeasurableSet s := by
  refine TauCeti.IsSemialgebraic.induction (fun p => ?_) (fun p => ?_)
    MeasurableSet.empty (fun _ _ ih => ih.compl) (fun _ _ _ _ ih1 ih2 => ih1.union ih2) hs
  · exact (isClosed_eq (continuous_mvPolynomial_eval p) continuous_const).measurableSet
  · exact (isOpen_lt continuous_const (continuous_mvPolynomial_eval p)).measurableSet

/-! ## 1. `ℚ`-Semialgebraic Sets, Effective Semialgebraic Periods, and `wanSemialgDeg` -/

/-- A subset `s ⊆ σ → ℝ` is `ℚ`-semialgebraic if it lies in the set algebra generated by zero sets
and positivity sets of multivariate polynomials with rational coefficients. -/
def IsRatSemialgebraic {σ : Type*} (s : Set (σ → ℝ)) : Prop :=
  s ∈ MeasureTheory.generateSetAlgebra
    (Set.range (fun p : MvPolynomial σ ℚ =>
        {x : σ → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p = 0}) ∪
      Set.range (fun p : MvPolynomial σ ℚ =>
        {x : σ → ℝ | 0 < MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p}))

theorem isRatSemialgebraic_eval_eq_zero {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p = 0} :=
  MeasureTheory.self_subset_generateSetAlgebra (Or.inl ⟨p, rfl⟩)

theorem isRatSemialgebraic_eval_pos {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | 0 < MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p} :=
  MeasureTheory.self_subset_generateSetAlgebra (Or.inr ⟨p, rfl⟩)

theorem IsRatSemialgebraic.induction {σ : Type*} {motive : Set (σ → ℝ) → Prop}
    (eq_zero : ∀ p : MvPolynomial σ ℚ,
      motive {x : σ → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p = 0})
    (pos : ∀ p : MvPolynomial σ ℚ,
      motive {x : σ → ℝ | 0 < MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p})
    (empty : motive ∅)
    (compl : ∀ s, IsRatSemialgebraic s → motive s → motive sᶜ)
    (union : ∀ s t, IsRatSemialgebraic s → IsRatSemialgebraic t →
      motive s → motive t → motive (s ∪ t))
    {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) : motive s := by
  induction hs using MeasureTheory.generateSetAlgebra_induction with
  | base u hu => rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp only [eq_zero, pos]
  | empty => exact empty
  | compl u hu ih => exact compl u hu ih
  | union u v hu hv ihu ihv => exact union u v hu hv ihu ihv

/-- Every `ℚ`-semialgebraic set is a `TauCeti.IsSemialgebraic` set over `ℝ`. -/
theorem IsRatSemialgebraic.isSemialgebraic {σ : Type*} {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : TauCeti.IsSemialgebraic s := by
  refine hs.induction (motive := TauCeti.IsSemialgebraic) (fun p => ?_) (fun p => ?_)
    TauCeti.isSemialgebraic_empty
    (fun _ _ ih => ih.compl)
    (fun _ _ _ _ ih1 ih2 => ih1.union ih2)
  · convert TauCeti.isSemialgebraic_eval_eq_zero (p.map (algebraMap ℚ ℝ)) using 1
    ext x
    simp [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom]
  · convert TauCeti.isSemialgebraic_eval_pos (p.map (algebraMap ℚ ℝ)) using 1
    ext x
    simp [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom]

theorem IsRatSemialgebraic.measurableSet {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) : MeasurableSet s :=
  isSemialgebraic_measurableSet hs.isSemialgebraic

theorem isRatSemialgebraic_empty {σ : Type*} : IsRatSemialgebraic (∅ : Set (σ → ℝ)) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.empty_mem

theorem isRatSemialgebraic_univ {σ : Type*} : IsRatSemialgebraic (Set.univ : Set (σ → ℝ)) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.univ_mem

theorem IsRatSemialgebraic.compl {σ : Type*} {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic sᶜ :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.compl_mem hs

theorem IsRatSemialgebraic.union {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) :
    IsRatSemialgebraic (s ∪ t) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.union_mem hs ht

theorem IsRatSemialgebraic.inter {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) :
    IsRatSemialgebraic (s ∩ t) :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra.inter_mem hs ht

theorem IsRatSemialgebraic.sdiff {σ : Type*} {s t : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) :
    IsRatSemialgebraic (s \ t) :=
  hs.inter ht.compl

theorem IsRatSemialgebraic.biUnion_finset {σ ι : Type*} (S : Finset ι) {s : ι → Set (σ → ℝ)}
    (hs : ∀ i ∈ S, IsRatSemialgebraic (s i)) :
    IsRatSemialgebraic (⋃ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isRatSemialgebraic_empty
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hs a (Finset.mem_insert_self a t)).union
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

theorem IsRatSemialgebraic.iInter {σ ι : Type*} [Finite ι] {s : ι → Set (σ → ℝ)}
    (hs : ∀ i, IsRatSemialgebraic (s i)) :
    IsRatSemialgebraic (⋂ i, s i) := by
  classical
  have := Fintype.ofFinite ι
  have heq : (⋂ i : ι, s i) = ⋂ i ∈ (Finset.univ : Finset ι), s i := by simp
  rw [heq]
  exact Finset.induction_on Finset.univ (by simpa using isRatSemialgebraic_univ)
    (fun a t _ ih => by
      rw [Finset.set_biInter_insert]
      exact (hs a).inter ih)

theorem isRatSemialgebraic_eval_nonpos {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p ≤ 0} := by
  simpa only [Set.compl_ofPred, not_lt] using (isRatSemialgebraic_eval_pos p).compl

theorem isRatSemialgebraic_eval_nonneg {σ : Type*} (p : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ | 0 ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p} := by
  convert isRatSemialgebraic_eval_nonpos (-p) using 1
  ext x
  simp only [Set.mem_ofPred_eq, map_neg, neg_nonpos]

theorem isRatSemialgebraic_eval_le {σ : Type*} (p q : MvPolynomial σ ℚ) :
    IsRatSemialgebraic {x : σ → ℝ |
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x q} := by
  convert isRatSemialgebraic_eval_nonneg (q - p) using 1
  ext x
  simp only [Set.mem_ofPred_eq, map_sub, sub_nonneg]

private lemma eval₂Hom_bind₁_rat {σ τ : Type*} (f : σ → MvPolynomial τ ℚ)
    (x : τ → ℝ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ)
        (fun i => MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (f i)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    simp only [MvPolynomial.bind₁_monomial, map_mul, MvPolynomial.eval₂Hom_C, map_prod,
      map_pow, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  | add p q hp hq =>
    simp only [map_add, hp, hq]

theorem IsRatSemialgebraic.preimage_eval {σ τ : Type*} (f : σ → MvPolynomial τ ℚ)
    {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic ((fun (x : τ → ℝ) (i : σ) =>
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (f i)) ⁻¹' s) := by
  refine hs.induction
    (motive := fun s => IsRatSemialgebraic ((fun (x : τ → ℝ) (i : σ) =>
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (f i)) ⁻¹' s))
    (fun p => ?_) (fun p => ?_)
    isRatSemialgebraic_empty
    (fun _ _ ih => ih.compl)
    (fun _ _ _ _ ih1 ih2 => ih1.union ih2)
  · convert isRatSemialgebraic_eval_eq_zero (MvPolynomial.bind₁ f p) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval₂Hom_bind₁_rat]
  · convert isRatSemialgebraic_eval_pos (MvPolynomial.bind₁ f p) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval₂Hom_bind₁_rat]

theorem IsRatSemialgebraic.preimage_comp {σ τ : Type*} (g : σ → τ)
    {s : Set (σ → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic ((fun (x : τ → ℝ) => x ∘ g) ⁻¹' s) := by
  convert hs.preimage_eval (fun i : σ => MvPolynomial.X (g i)) using 1
  ext x
  simp only [Set.mem_preimage, MvPolynomial.eval₂Hom_X']
  rfl

theorem IsRatSemialgebraic.image_appendEquiv_prod {m n : ℕ}
    {s : Set (Fin m → ℝ)} {t : Set (Fin n → ℝ)}
    (hs : IsRatSemialgebraic s) (ht : IsRatSemialgebraic t) :
    IsRatSemialgebraic (Fin.appendEquiv m n '' (s ×ˢ t)) := by
  rw [Equiv.image_eq_preimage_symm]
  have heq : (Fin.appendEquiv m n).symm ⁻¹' (s ×ˢ t) =
      ((fun x : Fin (m + n) → ℝ => x ∘ Fin.castAdd n) ⁻¹' s) ∩
      ((fun x : Fin (m + n) → ℝ => x ∘ Fin.natAdd m) ⁻¹' t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]
    rfl
  rw [heq]
  exact (hs.preimage_comp (Fin.castAdd n)).inter (ht.preimage_comp (Fin.natAdd m))

/-- Translation by a rational vector in `ℝ^d`. -/
def ratShift {d : ℕ} (v : Fin d → ℚ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i + (v i : ℝ)

theorem IsRatSemialgebraic.image_ratShift {d : ℕ} (v : Fin d → ℚ)
    {s : Set (Fin d → ℝ)} (hs : IsRatSemialgebraic s) :
    IsRatSemialgebraic (ratShift v '' s) := by
  have himg : ratShift v '' s =
      (fun (x : Fin d → ℝ) (i : Fin d) =>
        MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X i - MvPolynomial.C (v i))) ⁻¹' s := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ext i
      simp only [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, eq_ratCast, ratShift,
        add_sub_cancel_right]
    · intro hy
      refine ⟨fun i => y i - (v i : ℝ), ?_, ?_⟩
      · convert hy using 1
        ext i
        simp only [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, eq_ratCast]
      · ext i
        simp [ratShift]
  rw [himg]
  exact hs.preimage_eval _

/-- Sign-condition normal form for `ℚ`-semialgebraic sets. -/
theorem IsRatSemialgebraic.exists_eq_setOf_sign_eval {σ : Type*} {s : Set (σ → ℝ)}
    (hs : IsRatSemialgebraic s) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℚ) (Φ : (Fin m → SignType) → Bool),
      s = {x | Φ (fun i => SignType.sign (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (p i))) = true} := by
  refine hs.induction
    (motive := fun s =>
      ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℚ) (Φ : (Fin m → SignType) → Bool),
        s = {x | Φ (fun i => SignType.sign (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (p i))) = true})
    (fun p => ⟨1, fun _ => p, fun ε => decide (ε 0 = 0), by simp⟩)
    (fun p => ⟨1, fun _ => p, fun ε => decide (ε 0 = 1), by simp [sign_eq_one_iff]⟩)
    ⟨0, Fin.elim0, fun _ => false, by simp⟩
    (fun s _ ⟨m, p, Φ, hs⟩ => ⟨m, p, fun ε => !(Φ ε), by ext x; simp [hs]⟩)
    (fun s t _ _ ⟨m, p, Φ, hs⟩ ⟨m', p', Φ', ht⟩ =>
      ⟨m + m', Fin.append p p',
        fun ε => Φ (fun i => ε (Fin.castAdd m' i)) || Φ' (fun i => ε (Fin.natAdd m i)), ?_⟩)
  ext x
  simp [hs, ht]

private lemma countable_mvPolynomial_fin_rat (d : ℕ) :
    Countable (MvPolynomial (Fin d) ℚ) := by
  let ofList : List ((Fin d → ℕ) × ℚ) → MvPolynomial (Fin d) ℚ :=
    fun l => (l.map fun p =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.1) p.2).sum
  have hsurj : Function.Surjective ofList := by
    intro p
    refine ⟨p.support.toList.map fun e => (fun i => e i, p.coeff e), ?_⟩
    simp only [ofList, List.map_map]
    have hfun : (fun e : Fin d →₀ ℕ =>
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => e i) (p.coeff e)) =
        fun e : Fin d →₀ ℕ => MvPolynomial.monomial e (p.coeff e) := by
      funext e
      have he : Finsupp.equivFunOnFinite.symm (fun i => e i) = e := by
        apply Finsupp.ext
        intro i
        rfl
      rw [he]
    rw [Function.comp_def]
    simp_rw [hfun]
    have hsum : (p.support.toList.map fun e => MvPolynomial.monomial e (p.coeff e)).sum =
        ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    exact (MvPolynomial.as_sum p).symm
  exact hsurj.countable

private lemma countable_signType_pred (m : ℕ) :
    Countable ((Fin m → SignType) → Bool) := by
  have hfin : Finite SignType := by
    have hsurj : Function.Surjective (fun i : Fin 3 =>
        match i.1 with
        | 0 => SignType.zero
        | 1 => SignType.pos
        | _ => SignType.neg) := by
      rintro (_ | _ | _)
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    exact Finite.of_surjective _ hsurj
  exact inferInstance

/-- There are only countably many `ℚ`-semialgebraic subsets of `ℝ^d`. -/
theorem countable_isRatSemialgebraic (d : ℕ) :
    {s : Set (Fin d → ℝ) | IsRatSemialgebraic s}.Countable := by
  have : Countable (MvPolynomial (Fin d) ℚ) := countable_mvPolynomial_fin_rat d
  have : ∀ m : ℕ, Countable ((Fin m → SignType) → Bool) := countable_signType_pred
  let enc : (Σ m : ℕ, (Fin m → MvPolynomial (Fin d) ℚ) × ((Fin m → SignType) → Bool)) →
      Set (Fin d → ℝ) :=
    fun ⟨_, p, Φ⟩ =>
      {x | Φ (fun i => SignType.sign (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (p i))) = true}
  have hsub : {s : Set (Fin d → ℝ) | IsRatSemialgebraic s} ⊆ Set.range enc := by
    intro s hs
    obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    exact ⟨⟨m, p, Φ⟩, rfl⟩
  exact (Set.countable_range enc).mono hsub

/-- Unit cube `[0, 1]^k ⊆ ℝ^k` as a subset of `Fin k → ℝ`. -/
def ratUnitCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1)

theorem isRatSemialgebraic_ratUnitCube (k : ℕ) : IsRatSemialgebraic (ratUnitCube k) := by
  have heq : ratUnitCube k =
      ⋂ i : Fin k,
        ({x : Fin k → ℝ | 0 ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X i)} ∩
         {x : Fin k → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X i) ≤
           MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (1 : MvPolynomial (Fin k) ℚ)}) := by
    ext x
    simp only [ratUnitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, MvPolynomial.eval₂Hom_X', map_one]
  rw [heq]
  exact IsRatSemialgebraic.iInter fun i =>
    (isRatSemialgebraic_eval_nonneg _).inter (isRatSemialgebraic_eval_le _ _)

theorem isBounded_ratUnitCube (k : ℕ) : Bornology.IsBounded (ratUnitCube k) :=
  (isCompact_univ_pi fun _ : Fin k => isCompact_Icc).isBounded

theorem volume_ratUnitCube (k : ℕ) : volume (ratUnitCube k) = 1 := by
  simp only [ratUnitCube, MeasureTheory.volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one]

private lemma volume_image_appendEquiv_prod {m n : ℕ}
    (s : Set (Fin m → ℝ)) (t : Set (Fin n → ℝ)) :
    volume (Fin.appendEquiv m n '' (s ×ˢ t)) = volume s * volume t := by
  let me : (Fin (m + n) → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin n → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))
  have hmp_congr : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)
      volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + n) => (volume : Measure ℝ))
      finSumFinEquiv
  have hmp : MeasurePreserving me volume (volume.prod volume) :=
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
      hmp_congr.symm
  have hme_eq : (me : (Fin (m + n) → ℝ) → (Fin m → ℝ) × (Fin n → ℝ)) =
      (Fin.appendEquiv m n).symm := by
    funext x
    apply (Fin.appendEquiv m n).injective
    rw [Equiv.apply_symm_apply]
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h1 : (Fin.appendEquiv m n) (me x) (Fin.castAdd n j) = (me x).1 j := by
        simp [Fin.appendEquiv]
      rw [h1]
      exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (m + n) => ℝ) finSumFinEquiv x (Sum.inl j)
    · have h1 : (Fin.appendEquiv m n) (me x) (Fin.natAdd m j) = (me x).2 j := by
        simp [Fin.appendEquiv]
      rw [h1]
      exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (m + n) => ℝ) finSumFinEquiv x (Sum.inr j)
  have heq : Fin.appendEquiv m n '' (s ×ˢ t) = me ⁻¹' (s ×ˢ t) := by
    rw [Equiv.image_eq_preimage_symm, ← hme_eq]
  rw [heq, hmp.measure_preimage_emb me.measurableEmbedding, Measure.prod_prod]

private lemma isBounded_image_appendEquiv_prod {m n : ℕ}
    {s : Set (Fin m → ℝ)} {t : Set (Fin n → ℝ)}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) :
    Bornology.IsBounded (Fin.appendEquiv m n '' (s ×ˢ t)) := by
  obtain ⟨R₁, hR₁⟩ := hs.subset_closedBall (0 : Fin m → ℝ)
  obtain ⟨R₂, hR₂⟩ := ht.subset_closedBall (0 : Fin n → ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (m + n) → ℝ)]
  refine ⟨max R₁ R₂, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hu' : ‖u‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hu
      simpa [Fin.appendEquiv] using (norm_le_pi_norm u j).trans (hu'.trans (le_max_left R₁ R₂))
    · have hv' : ‖v‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hv
      simpa [Fin.appendEquiv] using (norm_le_pi_norm v j).trans (hv'.trans (le_max_right R₁ R₂))
  · have hu' : ‖u‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hu
    exact (norm_nonneg u).trans (hu'.trans (le_max_left R₁ R₂))

private lemma volume_ratShift_image {d : ℕ} (v : Fin d → ℚ) (s : Set (Fin d → ℝ)) :
    volume (ratShift v '' s) = volume s := by
  let w : Fin d → ℝ := fun i => (v i : ℝ)
  have himg : ratShift v '' s = (fun x : Fin d → ℝ => x + (-w)) ⁻¹' s := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ext i; simp [ratShift, w]
    · intro hy
      refine ⟨y + (-w), hy, ?_⟩
      ext i; simp [ratShift, w]
  rw [himg]
  exact MeasureTheory.measure_preimage_add_right volume (-w) s

private lemma isBounded_ratShift_image {d : ℕ} (v : Fin d → ℚ)
    {s : Set (Fin d → ℝ)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (ratShift v '' s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : Fin d → ℝ)
  let w : Fin d → ℝ := fun i => (v i : ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
  refine ⟨R + ‖w‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have heq : ratShift v x = x + w := by ext i; rfl
  rw [Metric.mem_closedBall, dist_zero_right, heq]
  linarith [norm_add_le x w, hnorm]

private lemma exists_disjoint_ratShift_union {d : ℕ} (hd : 0 < d)
    {A B : Set (Fin d → ℝ)}
    (hA_sa : IsRatSemialgebraic A) (hB_sa : IsRatSemialgebraic B)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B) :
    ∃ C : Set (Fin d → ℝ),
      IsRatSemialgebraic C ∧ Bornology.IsBounded C ∧
        volume C = volume A + volume B := by
  obtain ⟨R₁, hR₁⟩ := hA_bdd.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨R₂, hR₂⟩ := hB_bdd.subset_closedBall (0 : Fin d → ℝ)
  set R : ℕ := Nat.ceil (max (max R₁ R₂) 0) + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  let idx0 : Fin d := ⟨0, hd⟩
  let v : Fin d → ℚ := fun i => if i = idx0 then ((3 * R : ℕ) : ℚ) else 0
  refine ⟨A ∪ ratShift v '' B, hA_sa.union (hB_sa.image_ratShift v),
    hA_bdd.union (isBounded_ratShift_image v hB_bdd), ?_⟩
  have hdisj : Disjoint A (ratShift v '' B) := by
    rw [Set.disjoint_left]
    rintro y hyA ⟨x, hxB, rfl⟩
    have hA_norm : ‖ratShift v x‖ ≤ R₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hyA
    have hB_norm : ‖x‖ ≤ R₂ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hxB
    have hA0 : |ratShift v x idx0| ≤ (R : ℝ) := by
      have h1 : |ratShift v x idx0| ≤ R₁ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (ratShift v x) idx0).trans hA_norm
      have h2 : R₁ ≤ max (max R₁ R₂) 0 := (le_max_left R₁ R₂).trans (le_max_left _ 0)
      have h3 : max (max R₁ R₂) 0 ≤ (Nat.ceil (max (max R₁ R₂) 0) : ℝ) := Nat.le_ceil _
      have h4 : (Nat.ceil (max (max R₁ R₂) 0) : ℝ) ≤ (R : ℝ) := by
        simp only [R]; push_cast; linarith
      exact h1.trans (h2.trans (h3.trans h4))
    have hB0 : |x idx0| ≤ (R : ℝ) := by
      have h1 : |x idx0| ≤ R₂ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x idx0).trans hB_norm
      have h2 : R₂ ≤ max (max R₁ R₂) 0 := (le_max_right R₁ R₂).trans (le_max_left _ 0)
      have h3 : max (max R₁ R₂) 0 ≤ (Nat.ceil (max (max R₁ R₂) 0) : ℝ) := Nat.le_ceil _
      have h4 : (Nat.ceil (max (max R₁ R₂) 0) : ℝ) ≤ (R : ℝ) := by
        simp only [R]; push_cast; linarith
      exact h1.trans (h2.trans (h3.trans h4))
    have hcoord : ratShift v x idx0 = x idx0 + 3 * (R : ℝ) := by
      simp [ratShift, v]
    rw [hcoord] at hA0
    have hA_ub : x idx0 + 3 * (R : ℝ) ≤ (R : ℝ) := (abs_le.mp hA0).2
    have hB_lb : -(R : ℝ) ≤ x idx0 := (abs_le.mp hB0).1
    linarith
  rw [MeasureTheory.measure_union hdisj (hB_sa.image_ratShift v).measurableSet,
    volume_ratShift_image]

/-- Concrete single-set real semialgebraic volume realization in positive ambient dimension `d`:
`0 < d` and `|r|` is the exact Lebesgue volume of a single finite-volume `ℚ`-semialgebraic (hence
`TauCeti.IsSemialgebraic`) set `S ⊆ ℝ^d` (`volume S = ENNReal.ofReal |r|`, allowing unbounded or
bounded finite-volume sets). -/
def HasRealSingleVolDeg (d : ℕ) (r : ℝ) : Prop :=
  0 < d ∧ ∃ S : Set (Fin d → ℝ),
    IsRatSemialgebraic S ∧ volume S = ENNReal.ofReal |r|

/-- Concrete real effective semialgebraic periods: real numbers `r` whose absolute value `|r|` is
the exact Lebesgue volume of a single finite-volume `ℚ`-semialgebraic set in `ℝ^d` (`0 < d`). -/
def RealEffectiveSemialgebraicPeriods : Set ℝ :=
  {r : ℝ | ∃ d : ℕ, HasRealSingleVolDeg d r}

/-- Concrete complex effective semialgebraic periods: complex numbers `z` whose real and imaginary
parts lie in `RealEffectiveSemialgebraicPeriods`. -/
def EffectiveSemialgebraicPeriods : Set ℂ :=
  {z : ℂ | z.re ∈ RealEffectiveSemialgebraicPeriods ∧ z.im ∈ RealEffectiveSemialgebraicPeriods}

/-- Concrete real Wan semialgebraic volume degree `wanRealSemialgDeg r`: `0` when `r = 0`, and
otherwise the least positive ambient dimension `d ≥ 1` of a single finite-volume
`ℚ`-semialgebraic set in `ℝ^d` of Lebesgue volume `|r|` (and `0` outside
`RealEffectiveSemialgebraicPeriods`). -/
def wanRealSemialgDeg (r : ℝ) : ℕ :=
  open scoped Classical in
  if r = 0 then 0 else if h : ∃ d : ℕ, HasRealSingleVolDeg d r then Nat.find h else 0

/-- Concrete complex Wan semialgebraic volume degree `wanSemialgDeg z`: the maximum of the real
and imaginary single-volume Wan degrees `max (wanRealSemialgDeg z.re) (wanRealSemialgDeg z.im)`. -/
def wanSemialgDeg (z : ℂ) : ℕ :=
  max (wanRealSemialgDeg z.re) (wanRealSemialgDeg z.im)

/-- Auxiliary bounded signed-difference volume realization in ambient dimension `d`: `r` is the
signed difference `(volume A).toReal - (volume B).toReal` of two bounded `ℚ`-semialgebraic sets
in `ℝ^d`. -/
def HasRealSignedVolDeg (d : ℕ) (r : ℝ) : Prop :=
  ∃ A B : Set (Fin d → ℝ),
    IsRatSemialgebraic A ∧ IsRatSemialgebraic B ∧
    Bornology.IsBounded A ∧ Bornology.IsBounded B ∧
    r = (volume A).toReal - (volume B).toReal

/-- Auxiliary model: real numbers realized as signed differences of volumes of bounded
`ℚ`-semialgebraic sets. -/
def SignedRealSemialgebraicPeriods : Set ℝ :=
  {r : ℝ | ∃ d : ℕ, HasRealSignedVolDeg d r}

/-- Auxiliary model: complex numbers whose real and imaginary parts are signed differences of
volumes of bounded `ℚ`-semialgebraic sets. -/
def SignedSemialgebraicPeriods : Set ℂ :=
  {z : ℂ | z.re ∈ SignedRealSemialgebraicPeriods ∧ z.im ∈ SignedRealSemialgebraicPeriods}

theorem HasRealSingleVolDeg.mono {d d' : ℕ} {r : ℝ} (hd : d ≤ d')
    (h : HasRealSingleVolDeg d r) : HasRealSingleVolDeg d' r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hd_pos, S, hS_sa, hS_vol⟩ := h
  refine ⟨by omega, Fin.appendEquiv d k '' (S ×ˢ ratUnitCube k),
    hS_sa.image_appendEquiv_prod (isRatSemialgebraic_ratUnitCube k), ?_⟩
  rw [volume_image_appendEquiv_prod, volume_ratUnitCube, mul_one, hS_vol]

theorem hasRealSingleVolDeg_zero {d : ℕ} (hd : 0 < d) : HasRealSingleVolDeg d 0 :=
  ⟨hd, ∅, isRatSemialgebraic_empty, by simp⟩

theorem hasRealSingleVolDeg_one {d : ℕ} (hd : 0 < d) : HasRealSingleVolDeg d 1 :=
  ⟨hd, ratUnitCube d, isRatSemialgebraic_ratUnitCube d, by simp [volume_ratUnitCube]⟩

theorem hasRealSingleVolDeg_neg {d : ℕ} {r : ℝ} (h : HasRealSingleVolDeg d r) :
    HasRealSingleVolDeg d (-r) := by
  obtain ⟨hd, S, hS_sa, hS_vol⟩ := h
  exact ⟨hd, S, hS_sa, by simpa [abs_neg] using hS_vol⟩

theorem hasRealSingleVolDeg_mul {d₁ d₂ : ℕ} {r₁ r₂ : ℝ}
    (h₁ : HasRealSingleVolDeg d₁ r₁) (h₂ : HasRealSingleVolDeg d₂ r₂) :
    HasRealSingleVolDeg (d₁ + d₂) (r₁ * r₂) := by
  obtain ⟨hd₁, S₁, hS₁_sa, hS₁_vol⟩ := h₁
  obtain ⟨hd₂, S₂, hS₂_sa, hS₂_vol⟩ := h₂
  refine ⟨by omega, Fin.appendEquiv d₁ d₂ '' (S₁ ×ˢ S₂),
    hS₁_sa.image_appendEquiv_prod hS₂_sa, ?_⟩
  rw [volume_image_appendEquiv_prod, hS₁_vol, hS₂_vol,
    ← ENNReal.ofReal_mul (abs_nonneg r₁), abs_mul]

/-- Every rational number has single-set Wan semialgebraic volume realization in dimension `1`. -/
theorem hasRealSingleVolDeg_rat (q : ℚ) : HasRealSingleVolDeg 1 (q : ℝ) := by
  let a : ℚ := |q|
  have ha0 : 0 ≤ a := abs_nonneg q
  let S : Set (Fin 1 → ℝ) :=
    {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X 0)} ∩
    {x : Fin 1 → ℝ | MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X 0) ≤
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.C a)}
  have hS_sa : IsRatSemialgebraic S :=
    (isRatSemialgebraic_eval_nonneg _).inter (isRatSemialgebraic_eval_le _ _)
  have hS_eq : S = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) (a : ℝ)) := by
    ext x
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, Fin.forall_fin_one, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, eq_ratCast]
  have hS_vol : volume S = ENNReal.ofReal |(q : ℝ)| := by
    rw [hS_eq, MeasureTheory.volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      Real.volume_Icc, sub_zero, a, Rat.cast_abs]
  exact ⟨zero_lt_one, S, hS_sa, hS_vol⟩

theorem wanRealSemialgDeg_zero : wanRealSemialgDeg 0 = 0 := by
  classical
  simp [wanRealSemialgDeg]

theorem wanRealSemialgDeg_le_of_hasRealSingleVolDeg {d : ℕ} {r : ℝ}
    (h : HasRealSingleVolDeg d r) : wanRealSemialgDeg r ≤ d := by
  classical
  by_cases hr : r = 0
  · rw [hr, wanRealSemialgDeg_zero]
    exact Nat.zero_le d
  · have hex : ∃ d' : ℕ, HasRealSingleVolDeg d' r := ⟨d, h⟩
    unfold wanRealSemialgDeg
    split_ifs
    exact Nat.find_min' hex h

theorem hasRealSingleVolDeg_wanRealSemialgDeg {r : ℝ} (hr0 : r ≠ 0)
    (hr : r ∈ RealEffectiveSemialgebraicPeriods) :
    HasRealSingleVolDeg (wanRealSemialgDeg r) r := by
  classical
  have hex : ∃ d : ℕ, HasRealSingleVolDeg d r := hr
  unfold wanRealSemialgDeg
  split_ifs with h0
  · exact (hr0 h0).elim
  · exact Nat.find_spec hex

theorem one_le_wanRealSemialgDeg_of_ne_zero {r : ℝ} (hr0 : r ≠ 0)
    (hr : r ∈ RealEffectiveSemialgebraicPeriods) :
    1 ≤ wanRealSemialgDeg r :=
  (hasRealSingleVolDeg_wanRealSemialgDeg hr0 hr).1

theorem wanRealSemialgDeg_one : wanRealSemialgDeg 1 = 1 :=
  le_antisymm (wanRealSemialgDeg_le_of_hasRealSingleVolDeg (hasRealSingleVolDeg_one zero_lt_one))
    (one_le_wanRealSemialgDeg_of_ne_zero one_ne_zero ⟨1, hasRealSingleVolDeg_one zero_lt_one⟩)

theorem wanRealSemialgDeg_rat_eq_one {q : ℚ} (hq : q ≠ 0) :
    wanRealSemialgDeg (q : ℝ) = 1 :=
  le_antisymm (wanRealSemialgDeg_le_of_hasRealSingleVolDeg (hasRealSingleVolDeg_rat q))
    (one_le_wanRealSemialgDeg_of_ne_zero (Rat.cast_ne_zero.mpr hq) ⟨1, hasRealSingleVolDeg_rat q⟩)

theorem wanSemialgDeg_zero : wanSemialgDeg 0 = 0 := by
  simp [wanSemialgDeg, wanRealSemialgDeg_zero]

theorem wanSemialgDeg_one : wanSemialgDeg 1 = 1 := by
  simp [wanSemialgDeg, wanRealSemialgDeg_one, wanRealSemialgDeg_zero]

theorem wanSemialgDeg_I : wanSemialgDeg Complex.I = 1 := by
  simp [wanSemialgDeg, wanRealSemialgDeg_one, wanRealSemialgDeg_zero]

theorem wanSemialgDeg_le_iff {d : ℕ} {z : ℂ} :
    wanSemialgDeg z ≤ d ↔ wanRealSemialgDeg z.re ≤ d ∧ wanRealSemialgDeg z.im ≤ d :=
  max_le_iff

theorem wanSemialgDeg_le_of_hasRealSingleVolDeg {d : ℕ} {z : ℂ}
    (hre : HasRealSingleVolDeg d z.re) (him : HasRealSingleVolDeg d z.im) :
    wanSemialgDeg z ≤ d :=
  max_le (wanRealSemialgDeg_le_of_hasRealSingleVolDeg hre)
    (wanRealSemialgDeg_le_of_hasRealSingleVolDeg him)

theorem rat_mem_effectiveSemialgebraicPeriods (q : ℚ) :
    (q : ℂ) ∈ EffectiveSemialgebraicPeriods :=
  ⟨⟨1, by simpa using hasRealSingleVolDeg_rat q⟩,
   ⟨1, by simpa using hasRealSingleVolDeg_zero zero_lt_one⟩⟩

theorem wanSemialgDeg_rat_eq_one {q : ℚ} (hq : q ≠ 0) : wanSemialgDeg (q : ℂ) = 1 := by
  simp [wanSemialgDeg, wanRealSemialgDeg_rat_eq_one hq, wanRealSemialgDeg_zero]

theorem wanSemialgDeg_rat_le_one (q : ℚ) : wanSemialgDeg (q : ℂ) ≤ 1 := by
  refine max_le ?_ ?_
  · exact wanRealSemialgDeg_le_of_hasRealSingleVolDeg (by simpa using hasRealSingleVolDeg_rat q)
  · simp [wanRealSemialgDeg_zero]

theorem I_mem_effectiveSemialgebraicPeriods : Complex.I ∈ EffectiveSemialgebraicPeriods :=
  ⟨⟨1, by rw [Complex.I_re]; exact hasRealSingleVolDeg_zero zero_lt_one⟩,
   ⟨1, by rw [Complex.I_im]; exact hasRealSingleVolDeg_one zero_lt_one⟩⟩

/-! ### Viu-Sos Dyadic Cube Subtraction for `ℚ`-Semialgebraic Sets -/

/-- Half-open dyadic cube `∏ i, [c i / 2^k, (c i + 1) / 2^k)` in `ℝ^D`. -/
def ratDyadicCube (D k : ℕ) (c : Fin D → ℤ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i =>
    Set.Ico (((c i : ℝ) / (2 : ℝ) ^ k)) (((c i : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Unique dyadic cell index `i ↦ ⌊x i * 2^k⌋` of a point `x ∈ ℝ^D` at scale `k`. -/
def ratDyadicIndex (D k : ℕ) (x : Fin D → ℝ) : Fin D → ℤ :=
  fun i => ⌊x i * (2 : ℝ) ^ k⌋

/-- Every half-open dyadic cube in `ℝ^D` is `ℚ`-semialgebraic. -/
theorem isRatSemialgebraic_ratDyadicCube (D k : ℕ) (c : Fin D → ℤ) :
    IsRatSemialgebraic (ratDyadicCube D k c) := by
  have heq : ratDyadicCube D k c =
      ⋂ i : Fin D,
        ({x : Fin D → ℝ |
            MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.C ((c i : ℚ) / (2 : ℚ) ^ k)) ≤
            MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X i)} ∩
         {x : Fin D → ℝ |
            0 < MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x
              (MvPolynomial.C (((c i : ℚ) + 1) / (2 : ℚ) ^ k) - MvPolynomial.X i)}) := by
    ext x
    simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, map_sub, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, eq_ratCast, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, sub_pos]
  rw [heq]
  exact IsRatSemialgebraic.iInter fun i =>
    (isRatSemialgebraic_eval_le _ _).inter (isRatSemialgebraic_eval_pos _)

private lemma mem_ratDyadicCube_iff_index_eq {D k : ℕ} {c : Fin D → ℤ} {x : Fin D → ℝ} :
    x ∈ ratDyadicCube D k c ↔ ratDyadicIndex D k x = c := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [ratDyadicCube, ratDyadicIndex, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico,
    funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_iff₀ h2k).mp h1, (lt_div_iff₀ h2k).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_iff₀ h2k).mpr h1, (lt_div_iff₀ h2k).mpr h2⟩

private lemma mem_ratDyadicCube_self (D k : ℕ) (x : Fin D → ℝ) :
    x ∈ ratDyadicCube D k (ratDyadicIndex D k x) :=
  mem_ratDyadicCube_iff_index_eq.mpr rfl

private lemma ratDyadicCube_nonempty (D k : ℕ) (c : Fin D → ℤ) :
    (ratDyadicCube D k c).Nonempty := by
  refine ⟨fun i => (c i : ℝ) / (2 : ℝ) ^ k, ?_⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico]
  intro i
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) h2k⟩

private lemma ratDyadicCube_pairwiseDisjoint (D k : ℕ) {c₁ c₂ : Fin D → ℤ} (hne : c₁ ≠ c₂) :
    Disjoint (ratDyadicCube D k c₁) (ratDyadicCube D k c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((mem_ratDyadicCube_iff_index_eq.mp hx₁).symm.trans (mem_ratDyadicCube_iff_index_eq.mp hx₂))

private lemma volume_ratDyadicCube (D k : ℕ) (c : Fin D → ℤ) :
    volume (ratDyadicCube D k c) = (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [ratDyadicCube, MeasureTheory.volume_pi_pi, Real.volume_Ico]
  have hsub : ∀ i : Fin D, ((c i : ℝ) + 1) / (2 : ℝ) ^ k - (c i : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    intro i; field_simp [h2k.ne']; ring
  simp [hsub]

private lemma ratDyadicCube_succ_subset (D k : ℕ) (x : Fin D → ℝ) :
    ratDyadicCube D (k + 1) (ratDyadicIndex D (k + 1) x) ⊆
      ratDyadicCube D k (ratDyadicIndex D k x) := by
  intro y hy
  rw [mem_ratDyadicCube_iff_index_eq] at hy
  have hx1 := mem_ratDyadicCube_self D (k + 1) x
  have hx0 := mem_ratDyadicCube_self D k x
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hx1 hx0 ⊢
  intro i
  set m : ℤ := ratDyadicIndex D k x i
  set n : ℤ := ratDyadicIndex D (k + 1) x i
  have hm_le : (m : ℝ) ≤ x i * (2 : ℝ) ^ k := (div_le_iff₀ h2k).mp (hx0 i).1
  have hm_lt : x i * (2 : ℝ) ^ k < (m : ℝ) + 1 := (lt_div_iff₀ h2k).mp (hx0 i).2
  have hn_le : (n : ℝ) ≤ x i * (2 : ℝ) ^ (k + 1) := (div_le_iff₀ h2k1).mp (hx1 i).1
  have hn_lt : x i * (2 : ℝ) ^ (k + 1) < (n : ℝ) + 1 := (lt_div_iff₀ h2k1).mp (hx1 i).2
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
  rw [hpow] at hn_le hn_lt
  have h2m_lt : (2 * m : ℤ) < n + 1 := by
    have : ((2 * m : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hn_lt_2m2 : n < 2 * m + 2 := by
    have : (n : ℝ) < ((2 * m + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h2m_le_nR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.lt_add_one_iff.mp h2m_lt
  have hn1_le_2m2R : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    have : ((n + 1 : ℤ) : ℝ) ≤ ((2 * m + 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hn_lt_2m2
    push_cast at this; linarith
  have hy_mem := mem_ratDyadicCube_iff_index_eq.mpr hy
  simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hy_mem
  constructor
  · have hleft : (m : ℝ) / (2 : ℝ) ^ k ≤ (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [hpow, div_le_div_iff₀ h2k (by positivity)]; nlinarith
    exact hleft.trans (hy_mem i).1
  · have hright : ((n : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
      rw [hpow, div_le_div_iff₀ (by positivity) h2k]; nlinarith
    exact (hy_mem i).2.trans_le hright

private lemma dist_lt_of_mem_same_ratDyadicCube {D k : ℕ} {c : Fin D → ℤ} {x y : Fin D → ℝ}
    (hx : x ∈ ratDyadicCube D k c) (hy : y ∈ ratDyadicCube D k c) :
    dist x y < ((2 : ℝ) ^ k)⁻¹ := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dist_pi_lt_iff (inv_pos.mpr h2k)]
  intro i
  simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hx hy
  rw [Real.dist_eq, abs_lt]
  have hdiff : ((c i : ℝ) + 1) / (2 : ℝ) ^ k - (c i : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    field_simp [h2k.ne']; ring
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

private lemma ratShift_ratDyadicCube {D k : ℕ} (c₁ c₂ : Fin D → ℤ) :
    let v : Fin D → ℚ := fun i => ((c₂ i - c₁ i : ℤ) : ℚ) / (2 : ℚ) ^ k
    ratShift v '' ratDyadicCube D k c₁ = ratDyadicCube D k c₂ := by
  intro v
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hv_cast : ∀ i : Fin D, (v i : ℝ) = ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k := by
    intro i; simp [v]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico, ratShift] at hx ⊢
    intro i
    rw [hv_cast i]
    have h1 : (c₁ i : ℝ) / (2 : ℝ) ^ k + ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
        (c₂ i : ℝ) / (2 : ℝ) ^ k := by field_simp [h2k.ne']; ring
    have h2 : ((c₁ i : ℝ) + 1) / (2 : ℝ) ^ k + ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
        ((c₂ i : ℝ) + 1) / (2 : ℝ) ^ k := by field_simp [h2k.ne']; ring
    constructor <;> linarith [(hx i).1, (hx i).2]
  · intro hy
    refine ⟨fun i => y i - (v i : ℝ), ?_, ?_⟩
    · simp only [ratDyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hy ⊢
      intro i
      rw [hv_cast i]
      have h1 : (c₂ i : ℝ) / (2 : ℝ) ^ k - ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
          (c₁ i : ℝ) / (2 : ℝ) ^ k := by field_simp [h2k.ne']; ring
      have h2 : ((c₂ i : ℝ) + 1) / (2 : ℝ) ^ k - ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
          ((c₁ i : ℝ) + 1) / (2 : ℝ) ^ k := by field_simp [h2k.ne']; ring
      constructor <;> linarith [(hy i).1, (hy i).2]
    · ext i; simp [ratShift]

private lemma finite_ratDyadicCubes_meeting_bounded {D k : ℕ} {S : Set (Fin D → ℝ)}
    (hS : Bornology.IsBounded S) :
    {c : Fin D → ℤ | (ratDyadicCube D k c ∩ S).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : Fin D → ℝ)
  set N : ℤ := ⌈max R 0 * (2 : ℝ) ^ k⌉ + 1
  have hsub : {c : Fin D → ℤ | (ratDyadicCube D k c ∩ S).Nonempty} ⊆
      Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N) := by
    intro c ⟨x, hxQ, hxS⟩ i _
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxS
    have hxi : |x i| ≤ max R 0 := by
      have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hnorm.trans (le_max_left R 0))
    have hci : c i = ⌊x i * (2 : ℝ) ^ k⌋ := (congrFun (mem_ratDyadicCube_iff_index_eq.mp hxQ) i).symm
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul_le : x i * (2 : ℝ) ^ k ≤ max R 0 * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (le_of_abs_le hxi) h2k.le
    have hmul_ge : -(max R 0 * (2 : ℝ) ^ k) ≤ x i * (2 : ℝ) ^ k := by
      have : -(max R 0) ≤ x i := neg_le_of_abs_le hxi
      nlinarith
    have hceil : max R 0 * (2 : ℝ) ^ k ≤ (⌈max R 0 * (2 : ℝ) ^ k⌉ : ℝ) := Int.le_ceil _
    rw [hci]
    refine ⟨?_, ?_⟩
    · have hlt : ((-N : ℤ) : ℝ) ≤ x i * (2 : ℝ) ^ k - 1 := by simp only [N]; push_cast; linarith
      have hfl : (x i * (2 : ℝ) ^ k - 1 : ℝ) < (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) := Int.sub_one_lt_floor _
      exact_mod_cast (hlt.trans_lt hfl).le
    · have hfl : (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) ≤ x i * (2 : ℝ) ^ k := Int.floor_le _
      have : (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
      exact_mod_cast this
  have hfin_box : (Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N)).Finite := by
    have hrange : Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N) ⊆
        Set.range (fun f : Fin D → ↥(Finset.Icc (-N) N) => fun i => (f i).1) := by
      intro c hc
      exact ⟨fun i => ⟨c i, Finset.mem_Icc.mpr (hc i (Set.mem_univ i))⟩, rfl⟩
    exact (Set.finite_range _).subset hrange
  exact hfin_box.subset hsub

private lemma finite_ratDyadicCubes_subset_bounded {D k : ℕ} {S : Set (Fin D → ℝ)}
    (hS : Bornology.IsBounded S) :
    {c : Fin D → ℤ | ratDyadicCube D k c ⊆ S}.Finite := by
  refine (finite_ratDyadicCubes_meeting_bounded (k := k) hS).subset fun c hc => ?_
  obtain ⟨x, hx⟩ := ratDyadicCube_nonempty D k c
  exact ⟨x, hx, hc hx⟩

private lemma volume_interior_eq_of_frontier_zero {D : ℕ} {A : Set (Fin D → ℝ)}
    (hA_fr : volume (frontier A) = 0) : volume (interior A) = volume A := by
  classical
  apply le_antisymm (measure_mono interior_subset)
  have hsub : A ⊆ interior A ∪ frontier A := fun x hx =>
    if h : x ∈ interior A then Or.inl h else Or.inr ⟨subset_closure hx, h⟩
  calc volume A ≤ volume (interior A ∪ frontier A) := measure_mono hsub
    _ ≤ volume (interior A) + volume (frontier A) := measure_union_le _ _
    _ = volume (interior A) := by simp [hA_fr]

private lemma volume_closure_eq_of_frontier_zero {D : ℕ} {B : Set (Fin D → ℝ)}
    (hB_fr : volume (frontier B) = 0) : volume (closure B) = volume B := by
  classical
  apply le_antisymm _ (measure_mono subset_closure)
  have hsub : closure B ⊆ B ∪ frontier B := fun x hx =>
    if h : x ∈ B then Or.inl h else Or.inr ⟨hx, fun hInt => h (interior_subset hInt)⟩
  calc volume (closure B) ≤ volume (B ∪ frontier B) := measure_mono hsub
    _ ≤ volume B + volume (frontier B) := measure_union_le _ _
    _ = volume B := by simp [hB_fr]

/-- **Viu-Sos Dyadic Cube Subtraction for `ℚ`-Semialgebraic Sets:**
Given bounded `ℚ`-semialgebraic sets `A, B ⊆ ℝ^D` with null frontiers and `volume B ≤ volume A`,
there exists a *single* bounded `ℚ`-semialgebraic set `C ⊆ A` with `volume C = volume A - volume B`.
Consequently, for arbitrary bounded `ℚ`-semialgebraic sets `A, B ⊆ ℝ^D` with null frontiers,
the signed difference `(volume A).toReal - (volume B).toReal` is realized as a single absolute
volume in ambient dimension `D` (`HasRealSingleVolDeg D`). -/
theorem ratSemialgebraic_viu_sos_subtraction_le {D : ℕ} {A B : Set (Fin D → ℝ)}
    (hA_sa : IsRatSemialgebraic A) (hB_sa : IsRatSemialgebraic B)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hA_fr : volume (frontier A) = 0) (hB_fr : volume (frontier B) = 0)
    (hvol : volume B ≤ volume A) :
    ∃ C : Set (Fin D → ℝ),
      C ⊆ A ∧ IsRatSemialgebraic C ∧ Bornology.IsBounded C ∧
      volume C = volume A - volume B := by
  rcases eq_or_lt_of_le hvol with heq | hlt
  · exact ⟨∅, Set.empty_subset A, isRatSemialgebraic_empty, Bornology.isBounded_empty, by
      simp [heq]⟩
  let innerIdx : ℕ → Finset (Fin D → ℤ) := fun k =>
    (finite_ratDyadicCubes_subset_bounded (k := k) hA_bdd).toFinset
  let outerIdx : ℕ → Finset (Fin D → ℤ) := fun k =>
    (finite_ratDyadicCubes_meeting_bounded (k := k) hB_bdd).toFinset
  let innerSet : ℕ → Set (Fin D → ℝ) := fun k => ⋃ c ∈ innerIdx k, ratDyadicCube D k c
  let outerSet : ℕ → Set (Fin D → ℝ) := fun k => ⋃ c ∈ outerIdx k, ratDyadicCube D k c
  have hinner_mem : ∀ k c, c ∈ innerIdx k ↔ ratDyadicCube D k c ⊆ A := fun k c => by simp [innerIdx]
  have houter_mem : ∀ k c, c ∈ outerIdx k ↔ (ratDyadicCube D k c ∩ B).Nonempty := fun k c => by
    simp [outerIdx]
  have hinner_mono : Monotone innerSet := by
    refine monotone_nat_of_le_succ fun k x hx => ?_
    simp only [innerSet, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨c, hc, hxQ⟩
    have hc_eq := mem_ratDyadicCube_iff_index_eq.mp hxQ
    refine ⟨ratDyadicIndex D (k + 1) x, ?_, mem_ratDyadicCube_self D (k + 1) x⟩
    rw [hinner_mem]
    exact (by simpa [hc_eq] using ratDyadicCube_succ_subset D k x :
      ratDyadicCube D (k + 1) (ratDyadicIndex D (k + 1) x) ⊆ ratDyadicCube D k c).trans
      ((hinner_mem k c).mp hc)
  have houter_anti : Antitone outerSet := by
    refine antitone_nat_of_succ_le fun k x hx => ?_
    simp only [outerSet, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨c, hc, hxQ⟩
    have hc_eq := mem_ratDyadicCube_iff_index_eq.mp hxQ
    refine ⟨ratDyadicIndex D k x, ?_, mem_ratDyadicCube_self D k x⟩
    rw [houter_mem]
    have hsub : ratDyadicCube D (k + 1) c ⊆ ratDyadicCube D k (ratDyadicIndex D k x) := by
      simpa [hc_eq] using ratDyadicCube_succ_subset D k x
    obtain ⟨b, hbQ, hbB⟩ := (houter_mem (k + 1) c).mp hc
    exact ⟨b, hsub hbQ, hbB⟩
  have hinner_cover : interior A ⊆ ⋃ k : ℕ, innerSet k := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : ((2 : ℝ) ^ k)⁻¹ < ε := by simpa [one_div, inv_pow] using hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simp only [innerSet, Set.mem_iUnion, exists_prop]
    refine ⟨ratDyadicIndex D k x, ?_, mem_ratDyadicCube_self D k x⟩
    rw [hinner_mem]
    intro y hy
    exact interior_subset (hball (Metric.mem_ball.mpr
      ((dist_lt_of_mem_same_ratDyadicCube hy (mem_ratDyadicCube_self D k x)).trans hk')))
  have houter_inter : ⋂ k : ℕ, outerSet k ⊆ closure B := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : ((2 : ℝ) ^ k)⁻¹ < ε := by simpa [one_div, inv_pow] using hk
    have hxk := Set.mem_iInter.mp hx k
    simp only [outerSet, Set.mem_iUnion, exists_prop] at hxk
    rcases hxk with ⟨c, hc, hxQ⟩
    obtain ⟨y, hyQ, hyB⟩ := (houter_mem k c).mp hc
    exact ⟨y, hyB, (dist_lt_of_mem_same_ratDyadicCube hxQ hyQ).trans hk'⟩
  have houter_meas : ∀ k, MeasurableSet (outerSet k) := fun k =>
    Finset.measurableSet_biUnion _ fun c _ => (isRatSemialgebraic_ratDyadicCube D k c).measurableSet
  have houter_vol : ∀ k, volume (outerSet k) =
      (outerIdx k).card * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
    intro k
    rw [MeasureTheory.measure_biUnion_finset
      (fun c₁ _ c₂ _ hne => ratDyadicCube_pairwiseDisjoint D k hne)
      (fun c _ => (isRatSemialgebraic_ratDyadicCube D k c).measurableSet)]
    simp [volume_ratDyadicCube]
  have hinner_vol : ∀ k, volume (innerSet k) =
      (innerIdx k).card * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
    intro k
    rw [MeasureTheory.measure_biUnion_finset
      (fun c₁ _ c₂ _ hne => ratDyadicCube_pairwiseDisjoint D k hne)
      (fun c _ => (isRatSemialgebraic_ratDyadicCube D k c).measurableSet)]
    simp [volume_ratDyadicCube]
  have hsup_ge : volume A ≤ ⨆ k : ℕ, volume (innerSet k) := by
    rw [← hinner_mono.measure_iUnion, ← volume_interior_eq_of_frontier_zero hA_fr]
    exact measure_mono hinner_cover
  have hinf_le : ⨅ k : ℕ, volume (outerSet k) ≤ volume B := by
    have h0_ne_top : volume (outerSet 0) ≠ ⊤ := by
      rw [houter_vol 0]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [← houter_anti.measure_iInter (fun k => (houter_meas k).nullMeasurableSet) ⟨0, h0_ne_top⟩,
      ← volume_closure_eq_of_frontier_zero hB_fr]
    exact measure_mono houter_inter
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨k₁, hk₁⟩ := iInf_lt_iff.mp (hinf_le.trans_lt hm1)
  obtain ⟨k₂, hk₂⟩ := lt_iSup_iff.mp (hm2.trans_le hsup_ge)
  set k : ℕ := max k₁ k₂
  have hvol_lt : volume (outerSet k) < volume (innerSet k) :=
    calc volume (outerSet k) ≤ volume (outerSet k₁) := measure_mono (houter_anti (le_max_left k₁ k₂))
      _ < m := hk₁
      _ < volume (innerSet k₂) := hk₂
      _ ≤ volume (innerSet k) := measure_mono (hinner_mono (le_max_right k₁ k₂))
  have hcard_le : (outerIdx k).card ≤ (innerIdx k).card := by
    rw [houter_vol k, hinner_vol k] at hvol_lt
    have hnat_lt : ((outerIdx k).card : ℝ≥0∞) < ((innerIdx k).card : ℝ≥0∞) := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right hge zero_le) hvol_lt
    exact le_of_lt (Nat.cast_lt.mp hnat_lt)
  have hφ_nonempty : Nonempty (↥(outerIdx k) ↪ ↥(innerIdx k)) := by
    have e1 := Fintype.equivFin ↥(outerIdx k)
    have e2 := Fintype.equivFin ↥(innerIdx k)
    have hle : Fintype.card ↥(outerIdx k) ≤ Fintype.card ↥(innerIdx k) := by simpa using hcard_le
    exact ⟨e1.toEmbedding.trans ((Fin.castLEEmb hle).trans e2.symm.toEmbedding)⟩
  obtain ⟨φ⟩ := hφ_nonempty
  classical
  let target : (Fin D → ℤ) → (Fin D → ℤ) := fun c =>
    if hc : c ∈ outerIdx k then (φ ⟨c, hc⟩).1 else c
  let v : (Fin D → ℤ) → (Fin D → ℚ) := fun c i =>
    ((target c i - c i : ℤ) : ℚ) / (2 : ℚ) ^ k
  set U : Set (Fin D → ℝ) := ⋃ c ∈ outerIdx k, ratShift (v c) '' (B ∩ ratDyadicCube D k c)
  have hU_sa : IsRatSemialgebraic U :=
    IsRatSemialgebraic.biUnion_finset (outerIdx k) fun c _ =>
      (hB_sa.inter (isRatSemialgebraic_ratDyadicCube D k c)).image_ratShift (v c)
  have hU_sub : U ⊆ A := by
    refine Set.iUnion₂_subset fun c hc => ?_
    have hv_eq : v c = fun i => (((φ ⟨c, hc⟩).1 i - c i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
      ext i; simp [v, target, hc]
    have himg : ratShift (v c) '' ratDyadicCube D k c = ratDyadicCube D k (φ ⟨c, hc⟩).1 :=
      hv_eq ▸ ratShift_ratDyadicCube c (φ ⟨c, hc⟩).1
    exact (Set.image_mono Set.inter_subset_right).trans
      (himg ▸ (hinner_mem k _).mp (φ ⟨c, hc⟩).2)
  have hU_disj : (outerIdx k : Set (Fin D → ℤ)).PairwiseDisjoint
      (fun c => ratShift (v c) '' (B ∩ ratDyadicCube D k c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hc₁' : c₁ ∈ outerIdx k := hc₁
    have hc₂' : c₂ ∈ outerIdx k := hc₂
    have hφ_ne : (φ ⟨c₁, hc₁'⟩).1 ≠ (φ ⟨c₂, hc₂'⟩).1 := fun heq =>
      hne (congrArg Subtype.val (φ.injective (Subtype.ext heq)))
    have himg1 : ratShift (v c₁) '' (B ∩ ratDyadicCube D k c₁) ⊆ ratDyadicCube D k (φ ⟨c₁, hc₁'⟩).1 := by
      have hv1 : v c₁ = fun i => (((φ ⟨c₁, hc₁'⟩).1 i - c₁ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
        ext i; simp [v, target, hc₁']
      exact (Set.image_mono Set.inter_subset_right).trans
        (hv1 ▸ (ratShift_ratDyadicCube c₁ (φ ⟨c₁, hc₁'⟩).1).subset)
    have himg2 : ratShift (v c₂) '' (B ∩ ratDyadicCube D k c₂) ⊆ ratDyadicCube D k (φ ⟨c₂, hc₂'⟩).1 := by
      have hv2 : v c₂ = fun i => (((φ ⟨c₂, hc₂'⟩).1 i - c₂ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
        ext i; simp [v, target, hc₂']
      exact (Set.image_mono Set.inter_subset_right).trans
        (hv2 ▸ (ratShift_ratDyadicCube c₂ (φ ⟨c₂, hc₂'⟩).1).subset)
    exact (ratDyadicCube_pairwiseDisjoint D k hφ_ne).mono himg1 himg2
  have hB_eq : B = ⋃ c ∈ outerIdx k, (B ∩ ratDyadicCube D k c) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun hx => ⟨ratDyadicIndex D k x, (houter_mem k _).mpr ⟨x, mem_ratDyadicCube_self D k x, hx⟩,
      hx, mem_ratDyadicCube_self D k x⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hB_disj : (outerIdx k : Set (Fin D → ℤ)).PairwiseDisjoint
      (fun c => B ∩ ratDyadicCube D k c) := fun _ _ _ _ hne =>
    (ratDyadicCube_pairwiseDisjoint D k hne).mono Set.inter_subset_right Set.inter_subset_right
  have hvol_U : volume U = volume B := by
    calc volume U = ∑ c ∈ outerIdx k, volume (ratShift (v c) '' (B ∩ ratDyadicCube D k c)) :=
          MeasureTheory.measure_biUnion_finset hU_disj fun c _ =>
            ((hB_sa.inter (isRatSemialgebraic_ratDyadicCube D k c)).image_ratShift (v c)).measurableSet
      _ = ∑ c ∈ outerIdx k, volume (B ∩ ratDyadicCube D k c) :=
          Finset.sum_congr rfl fun c _ => volume_ratShift_image (v c) _
      _ = volume (⋃ c ∈ outerIdx k, (B ∩ ratDyadicCube D k c)) :=
          (MeasureTheory.measure_biUnion_finset hB_disj fun c _ =>
            (hB_sa.inter (isRatSemialgebraic_ratDyadicCube D k c)).measurableSet).symm
      _ = volume B := by rw [← hB_eq]
  have hU_ne_top : volume U ≠ ⊤ := by rw [hvol_U]; exact ne_top_of_lt hlt
  refine ⟨A \ U, Set.sdiff_subset, hA_sa.sdiff hU_sa, hA_bdd.subset Set.sdiff_subset, ?_⟩
  rw [MeasureTheory.measure_sdiff hU_sub hU_sa.measurableSet.nullMeasurableSet hU_ne_top, hvol_U]

/-- **Single-Volume Realization of Signed Differences (Viu-Sos Subtraction):**
For any two bounded `ℚ`-semialgebraic sets `A, B ⊆ ℝ^D` (`0 < D`) with null frontiers, the signed
difference `(volume A).toReal - (volume B).toReal` is realized as the absolute volume of a *single*
bounded `ℚ`-semialgebraic set in `ℝ^D` (`HasRealSingleVolDeg D`), hence has
`wanRealSemialgDeg ≤ D`. -/
theorem ratSemialgebraic_viu_sos_subtraction {D : ℕ} (hD : 0 < D) {A B : Set (Fin D → ℝ)}
    (hA_sa : IsRatSemialgebraic A) (hB_sa : IsRatSemialgebraic B)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hA_fr : volume (frontier A) = 0) (hB_fr : volume (frontier B) = 0) :
    HasRealSingleVolDeg D ((volume A).toReal - (volume B).toReal) := by
  have hA_fin : volume A ≠ ⊤ := hA_bdd.measure_lt_top.ne
  have hB_fin : volume B ≠ ⊤ := hB_bdd.measure_lt_top.ne
  rcases le_total (volume B) (volume A) with hle | hle
  · obtain ⟨C, -, hC_sa, -, hC_vol⟩ :=
      ratSemialgebraic_viu_sos_subtraction_le hA_sa hB_sa hA_bdd hB_bdd hA_fr hB_fr hle
    refine ⟨hD, C, hC_sa, ?_⟩
    have hsub_nonneg : 0 ≤ (volume A).toReal - (volume B).toReal :=
      sub_nonneg.mpr ((ENNReal.toReal_le_toReal hB_fin hA_fin).mpr hle)
    rw [abs_of_nonneg hsub_nonneg, hC_vol, ← ENNReal.toReal_sub_of_le hle hA_fin,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hA_fin)]
  · obtain ⟨C, -, hC_sa, -, hC_vol⟩ :=
      ratSemialgebraic_viu_sos_subtraction_le hB_sa hA_sa hB_bdd hA_bdd hB_fr hA_fr hle
    refine ⟨hD, C, hC_sa, ?_⟩
    have hsub_nonpos : (volume A).toReal - (volume B).toReal ≤ 0 :=
      sub_nonpos.mpr ((ENNReal.toReal_le_toReal hA_fin hB_fin).mpr hle)
    have hneg_eq : -((volume A).toReal - (volume B).toReal) = (volume B).toReal - (volume A).toReal :=
      by ring
    rw [abs_of_nonpos hsub_nonpos, hneg_eq, hC_vol, ← ENNReal.toReal_sub_of_le hle hB_fin,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hB_fin)]

/-! ### Auxiliary Signed-Difference Period Subrings & Countability -/

theorem HasRealSignedVolDeg.mono {d d' : ℕ} {r : ℝ} (hd : d ≤ d')
    (h : HasRealSignedVolDeg d r) : HasRealSignedVolDeg d' r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨A, B, hA_sa, hB_sa, hA_bdd, hB_bdd, hr⟩ := h
  refine ⟨Fin.appendEquiv d k '' (A ×ˢ ratUnitCube k),
    Fin.appendEquiv d k '' (B ×ˢ ratUnitCube k),
    hA_sa.image_appendEquiv_prod (isRatSemialgebraic_ratUnitCube k),
    hB_sa.image_appendEquiv_prod (isRatSemialgebraic_ratUnitCube k),
    isBounded_image_appendEquiv_prod hA_bdd (isBounded_ratUnitCube k),
    isBounded_image_appendEquiv_prod hB_bdd (isBounded_ratUnitCube k), ?_⟩
  rw [volume_image_appendEquiv_prod, volume_image_appendEquiv_prod, volume_ratUnitCube,
    mul_one, mul_one]
  exact hr

theorem hasRealSignedVolDeg_zero (d : ℕ) : HasRealSignedVolDeg d 0 :=
  ⟨∅, ∅, isRatSemialgebraic_empty, isRatSemialgebraic_empty,
    Bornology.isBounded_empty, Bornology.isBounded_empty, by simp⟩

theorem hasRealSignedVolDeg_one (d : ℕ) : HasRealSignedVolDeg d 1 :=
  ⟨ratUnitCube d, ∅, isRatSemialgebraic_ratUnitCube d, isRatSemialgebraic_empty,
    isBounded_ratUnitCube d, Bornology.isBounded_empty, by simp [volume_ratUnitCube]⟩

theorem hasRealSignedVolDeg_neg {d : ℕ} {r : ℝ} (h : HasRealSignedVolDeg d r) :
    HasRealSignedVolDeg d (-r) := by
  obtain ⟨A, B, hA_sa, hB_sa, hA_bdd, hB_bdd, hr⟩ := h
  exact ⟨B, A, hB_sa, hA_sa, hB_bdd, hA_bdd, by linarith⟩

theorem hasRealSignedVolDeg_add {d₁ d₂ : ℕ} {r₁ r₂ : ℝ}
    (h₁ : HasRealSignedVolDeg d₁ r₁) (h₂ : HasRealSignedVolDeg d₂ r₂) :
    HasRealSignedVolDeg (max (max d₁ d₂) 1) (r₁ + r₂) := by
  set d := max (max d₁ d₂) 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  obtain ⟨A₁, B₁, hA₁_sa, hB₁_sa, hA₁_bdd, hB₁_bdd, hr₁⟩ :=
    h₁.mono ((le_max_left d₁ d₂).trans (le_max_left _ 1))
  obtain ⟨A₂, B₂, hA₂_sa, hB₂_sa, hA₂_bdd, hB₂_bdd, hr₂⟩ :=
    h₂.mono ((le_max_right d₁ d₂).trans (le_max_left _ 1))
  obtain ⟨A, hA_sa, hA_bdd, hA_vol⟩ :=
    exists_disjoint_ratShift_union hd hA₁_sa hA₂_sa hA₁_bdd hA₂_bdd
  obtain ⟨B, hB_sa, hB_bdd, hB_vol⟩ :=
    exists_disjoint_ratShift_union hd hB₁_sa hB₂_sa hB₁_bdd hB₂_bdd
  refine ⟨A, B, hA_sa, hB_sa, hA_bdd, hB_bdd, ?_⟩
  rw [hA_vol, hB_vol,
    ENNReal.toReal_add hA₁_bdd.measure_lt_top.ne hA₂_bdd.measure_lt_top.ne,
    ENNReal.toReal_add hB₁_bdd.measure_lt_top.ne hB₂_bdd.measure_lt_top.ne,
    hr₁, hr₂]
  ring

theorem hasRealSignedVolDeg_mul {d₁ d₂ : ℕ} {r₁ r₂ : ℝ}
    (h₁ : HasRealSignedVolDeg d₁ r₁) (h₂ : HasRealSignedVolDeg d₂ r₂) :
    HasRealSignedVolDeg (max (d₁ + d₂) 1) (r₁ * r₂) := by
  obtain ⟨A₁, B₁, hA₁_sa, hB₁_sa, hA₁_bdd, hB₁_bdd, hr₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂_sa, hB₂_sa, hA₂_bdd, hB₂_bdd, hr₂⟩ := h₂
  have hterm : ∀ {X : Set (Fin d₁ → ℝ)} {Y : Set (Fin d₂ → ℝ)},
      IsRatSemialgebraic X → IsRatSemialgebraic Y →
      Bornology.IsBounded X → Bornology.IsBounded Y →
      HasRealSignedVolDeg (d₁ + d₂) ((volume X).toReal * (volume Y).toReal) := by
    intro X Y hX_sa hY_sa hX_bdd hY_bdd
    refine ⟨Fin.appendEquiv d₁ d₂ '' (X ×ˢ Y), ∅,
      hX_sa.image_appendEquiv_prod hY_sa, isRatSemialgebraic_empty,
      isBounded_image_appendEquiv_prod hX_bdd hY_bdd, Bornology.isBounded_empty, ?_⟩
    rw [volume_image_appendEquiv_prod, ENNReal.toReal_mul]
    simp
  have hAA := hterm hA₁_sa hA₂_sa hA₁_bdd hA₂_bdd
  have hBB := hterm hB₁_sa hB₂_sa hB₁_bdd hB₂_bdd
  have hAB := hterm hA₁_sa hB₂_sa hA₁_bdd hB₂_bdd
  have hBA := hterm hB₁_sa hA₂_sa hB₁_bdd hA₂_bdd
  have h1 := hasRealSignedVolDeg_add hAA hBB
  have h2 := hasRealSignedVolDeg_add (hasRealSignedVolDeg_neg hAB) (hasRealSignedVolDeg_neg hBA)
  have hsum := hasRealSignedVolDeg_add h1 h2
  have hdim : max (max (max (max (d₁ + d₂) (d₁ + d₂)) 1) (max (max (d₁ + d₂) (d₁ + d₂)) 1)) 1 =
      max (d₁ + d₂) 1 := by omega
  rw [hdim] at hsum
  have hval : ((volume A₁).toReal * (volume A₂).toReal + (volume B₁).toReal * (volume B₂).toReal) +
      (-((volume A₁).toReal * (volume B₂).toReal) + -((volume B₁).toReal * (volume A₂).toReal)) =
      r₁ * r₂ := by
    rw [hr₁, hr₂]; ring
  rwa [hval] at hsum

theorem signedRealPeriods_zero_mem : (0 : ℝ) ∈ SignedRealSemialgebraicPeriods :=
  ⟨0, hasRealSignedVolDeg_zero 0⟩

theorem signedRealPeriods_one_mem : (1 : ℝ) ∈ SignedRealSemialgebraicPeriods :=
  ⟨0, hasRealSignedVolDeg_one 0⟩

theorem signedRealPeriods_add_mem {a b : ℝ}
    (ha : a ∈ SignedRealSemialgebraicPeriods) (hb : b ∈ SignedRealSemialgebraicPeriods) :
    a + b ∈ SignedRealSemialgebraicPeriods := by
  obtain ⟨_, h₁⟩ := ha
  obtain ⟨_, h₂⟩ := hb
  exact ⟨_, hasRealSignedVolDeg_add h₁ h₂⟩

theorem signedRealPeriods_neg_mem {a : ℝ}
    (ha : a ∈ SignedRealSemialgebraicPeriods) :
    -a ∈ SignedRealSemialgebraicPeriods := by
  obtain ⟨_, h⟩ := ha
  exact ⟨_, hasRealSignedVolDeg_neg h⟩

theorem signedRealPeriods_sub_mem {a b : ℝ}
    (ha : a ∈ SignedRealSemialgebraicPeriods) (hb : b ∈ SignedRealSemialgebraicPeriods) :
    a - b ∈ SignedRealSemialgebraicPeriods := by
  rw [sub_eq_add_neg]
  exact signedRealPeriods_add_mem ha (signedRealPeriods_neg_mem hb)

theorem signedRealPeriods_mul_mem {a b : ℝ}
    (ha : a ∈ SignedRealSemialgebraicPeriods) (hb : b ∈ SignedRealSemialgebraicPeriods) :
    a * b ∈ SignedRealSemialgebraicPeriods := by
  obtain ⟨_, h₁⟩ := ha
  obtain ⟨_, h₂⟩ := hb
  exact ⟨_, hasRealSignedVolDeg_mul h₁ h₂⟩

/-- Concrete subring of real signed-difference semialgebraic periods in `ℝ`. -/
def signedRealSemialgebraicPeriodsSubring : Subring ℝ where
  carrier := SignedRealSemialgebraicPeriods
  zero_mem' := signedRealPeriods_zero_mem
  one_mem' := signedRealPeriods_one_mem
  add_mem' := signedRealPeriods_add_mem
  neg_mem' := signedRealPeriods_neg_mem
  mul_mem' := signedRealPeriods_mul_mem

/-- Concrete subring of complex signed-difference semialgebraic periods in `ℂ`
(containing `ℚ`, `Complex.I`, and `EffectiveSemialgebraicPeriods`). -/
def signedSemialgebraicPeriodsSubring : Subring ℂ where
  carrier := SignedSemialgebraicPeriods
  zero_mem' := ⟨signedRealPeriods_zero_mem, signedRealPeriods_zero_mem⟩
  one_mem' := ⟨by rw [Complex.one_re]; exact signedRealPeriods_one_mem,
    by rw [Complex.one_im]; exact signedRealPeriods_zero_mem⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by rw [Complex.add_re]; exact signedRealPeriods_add_mem hx.1 hy.1,
     by rw [Complex.add_im]; exact signedRealPeriods_add_mem hx.2 hy.2⟩
  neg_mem' := fun {x} hx =>
    ⟨by rw [Complex.neg_re]; exact signedRealPeriods_neg_mem hx.1,
     by rw [Complex.neg_im]; exact signedRealPeriods_neg_mem hx.2⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨by
        rw [Complex.mul_re]
        exact signedRealPeriods_sub_mem
          (signedRealPeriods_mul_mem hx.1 hy.1) (signedRealPeriods_mul_mem hx.2 hy.2),
     by
        rw [Complex.mul_im]
        exact signedRealPeriods_add_mem
          (signedRealPeriods_mul_mem hx.1 hy.2) (signedRealPeriods_mul_mem hx.2 hy.1)⟩

/-- Countability of real signed-difference semialgebraic periods (and hence of
`RealEffectiveSemialgebraicPeriods`). -/
theorem countable_signedRealSemialgebraicPeriods :
    SignedRealSemialgebraicPeriods.Countable := by
  have hsub : SignedRealSemialgebraicPeriods ⊆
      ⋃ d : ℕ, (fun p : Set (Fin d → ℝ) × Set (Fin d → ℝ) =>
        (volume p.1).toReal - (volume p.2).toReal) ''
        ({s : Set (Fin d → ℝ) | IsRatSemialgebraic s} ×ˢ
         {s : Set (Fin d → ℝ) | IsRatSemialgebraic s}) := by
    rintro r ⟨d, A, B, hA, hB, -, -, rfl⟩
    exact Set.mem_iUnion.mpr ⟨d, ⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
  refine (Set.countable_iUnion fun d => ?_).mono hsub
  exact ((countable_isRatSemialgebraic d).prod (countable_isRatSemialgebraic d)).image _

theorem countable_signedSemialgebraicPeriods :
    SignedSemialgebraicPeriods.Countable := by
  have hsub : SignedSemialgebraicPeriods ⊆
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (SignedRealSemialgebraicPeriods ×ˢ SignedRealSemialgebraicPeriods) := by
    intro z hz
    exact ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, Complex.re_add_im z⟩
  exact ((countable_signedRealSemialgebraicPeriods.prod
    countable_signedRealSemialgebraicPeriods).image _).mono hsub

theorem countable_realEffectiveSemialgebraicPeriods :
    RealEffectiveSemialgebraicPeriods.Countable := by
  have hsub : RealEffectiveSemialgebraicPeriods ⊆
      ⋃ d : ℕ,
        ((fun S : Set (Fin d → ℝ) => (volume S).toReal) ''
          {s : Set (Fin d → ℝ) | IsRatSemialgebraic s}) ∪
        ((fun S : Set (Fin d → ℝ) => -(volume S).toReal) ''
          {s : Set (Fin d → ℝ) | IsRatSemialgebraic s}) := by
    rintro r ⟨d, -, S, hS, hvol⟩
    have htoReal : |r| = (volume S).toReal := by
      rw [hvol, ENNReal.toReal_ofReal (abs_nonneg r)]
    refine Set.mem_iUnion.mpr ⟨d, ?_⟩
    rcases le_total 0 r with hr0 | hr0
    · left
      refine ⟨S, hS, ?_⟩
      dsimp only
      rw [← htoReal, abs_of_nonneg hr0]
    · right
      refine ⟨S, hS, ?_⟩
      dsimp only
      rw [← htoReal, abs_of_nonpos hr0, neg_neg]
  refine (Set.countable_iUnion fun d => ?_).mono hsub
  exact ((countable_isRatSemialgebraic d).image _).union ((countable_isRatSemialgebraic d).image _)

theorem countable_effectiveSemialgebraicPeriods :
    EffectiveSemialgebraicPeriods.Countable := by
  have hsub : EffectiveSemialgebraicPeriods ⊆
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (RealEffectiveSemialgebraicPeriods ×ˢ RealEffectiveSemialgebraicPeriods) := by
    intro z hz
    exact ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, Complex.re_add_im z⟩
  exact ((countable_realEffectiveSemialgebraicPeriods.prod
    countable_realEffectiveSemialgebraicPeriods).image _).mono hsub

/-- Non-periods exist unconditionally in `ℝ` (and `ℂ`): since both `EffectiveSemialgebraicPeriods`
and `SignedSemialgebraicPeriods` are countable while `ℝ` is uncountable, almost every real number
is a non-period. -/
theorem exists_real_not_mem_signedSemialgebraicPeriods :
    ∃ x : ℝ, (x : ℂ) ∉ SignedSemialgebraicPeriods := by
  have hcnt : {x : ℝ | (x : ℂ) ∈ SignedSemialgebraicPeriods}.Countable :=
    countable_signedSemialgebraicPeriods.preimage Complex.ofReal_injective
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set ℝ).Countable := by
    convert hcnt using 1
    ext x
    simp [h x]
  exact Cardinal.not_countable_real huniv

theorem exists_real_not_mem_effectiveSemialgebraicPeriods :
    ∃ x : ℝ, (x : ℂ) ∉ EffectiveSemialgebraicPeriods := by
  have hcnt : {x : ℝ | (x : ℂ) ∈ EffectiveSemialgebraicPeriods}.Countable :=
    countable_effectiveSemialgebraicPeriods.preimage Complex.ofReal_injective
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set ℝ).Countable := by
    convert hcnt using 1
    ext x
    simp [h x]
  exact Cardinal.not_countable_real huniv

/-! ## 2. `piPowRegion n`: Concrete `TauCeti` Semialgebraicity, Compactness, Volume, & Wan Degree -/

/-- Explicit compact semialgebraic region in `ℝ^n × ℝ` (Corollary 4.4) whose `(n+1)`-dimensional
Lebesgue measure is `π^n`. -/
def piPowRegion (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ j : Fin n, p.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
        0 ≤ p.2 ∧ p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2)}

/-- Coordinate-space presentation `piPowRegionVec n ⊆ Fin (n + 1) → ℝ` of `piPowRegion n`, with
denominators cleared into a single polynomial inequality `x 0 * ∏ (1 + (x j.succ)^2) ≤ 4^n`. -/
def piPowRegionVec (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ j : Fin n, 0 ≤ x j.succ ∧ x j.succ ≤ 1) ∧
        0 ≤ x 0 ∧
        x 0 * ∏ j : Fin n, (1 + (x j.succ) ^ 2) ≤ (4 : ℝ) ^ n}

/-- Coordinate equivalence `(Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ)` sending `x` to
`(Fin.tail x, x 0)`. -/
def piPowCoordEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans (MeasurableEquiv.prodComm)

theorem piPowCoordEquiv_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    piPowCoordEquiv n x = (Fin.tail x, x 0) := by
  apply Prod.ext
  · ext j
    rfl
  · rfl

theorem measurePreserving_piPowCoordEquiv (n : ℕ) :
    MeasurePreserving (piPowCoordEquiv n) volume volume :=
  (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin n → ℝ)))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)

theorem piPowRegionVec_eq_preimage_piPowRegion (n : ℕ) :
    piPowRegionVec n = piPowCoordEquiv n ⁻¹' piPowRegion n := by
  ext x
  simp only [Set.mem_preimage, piPowCoordEquiv_apply, piPowRegion, piPowRegionVec,
    Set.mem_ofPred_eq, Set.mem_Icc, Fin.tail]
  have hden_pos : 0 < ∏ j : Fin n, (1 + (x j.succ) ^ 2) :=
    Finset.prod_pos fun j _ => by positivity
  have hprod_div : ∏ j : Fin n, (4 : ℝ) / (1 + (x j.succ) ^ 2) =
      (4 : ℝ) ^ n / ∏ j : Fin n, (1 + (x j.succ) ^ 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_div, le_div_iff₀ hden_pos]

/-- `piPowRegionVec n` is unconditionally `ℚ`-semialgebraic. -/
theorem isRatSemialgebraic_piPowRegionVec (n : ℕ) :
    IsRatSemialgebraic (piPowRegionVec n) := by
  let polyLHS : MvPolynomial (Fin (n + 1)) ℚ :=
    MvPolynomial.X 0 * ∏ j : Fin n, (1 + MvPolynomial.X j.succ ^ 2)
  let polyRHS : MvPolynomial (Fin (n + 1)) ℚ := MvPolynomial.C ((4 : ℚ) ^ n)
  have heq : piPowRegionVec n =
      (⋂ j : Fin n,
        ({x : Fin (n + 1) → ℝ |
            0 ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X j.succ)} ∩
         {x : Fin (n + 1) → ℝ |
            MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X j.succ) ≤
            MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (1 : MvPolynomial (Fin (n + 1)) ℚ)})) ∩
      ({x : Fin (n + 1) → ℝ |
          0 ≤ MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x (MvPolynomial.X 0)} ∩
       {x : Fin (n + 1) → ℝ |
          MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x polyLHS ≤
          MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x polyRHS}) := by
    ext x
    simp only [piPowRegionVec, polyLHS, polyRHS, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, map_mul, map_prod, map_add, map_one, map_pow, MvPolynomial.eval₂Hom_X',
      map_ofNat]
  rw [heq]
  exact (IsRatSemialgebraic.iInter fun j =>
    (isRatSemialgebraic_eval_nonneg _).inter (isRatSemialgebraic_eval_le _ _)).inter
    ((isRatSemialgebraic_eval_nonneg _).inter (isRatSemialgebraic_eval_le _ _))

/-- `piPowRegionVec n` is unconditionally a concrete `TauCeti.IsSemialgebraic` set. -/
theorem isSemialgebraic_piPowRegionVec (n : ℕ) :
    TauCeti.IsSemialgebraic (piPowRegionVec n) :=
  (isRatSemialgebraic_piPowRegionVec n).isSemialgebraic

private lemma continuous_piPowFn (n : ℕ) :
    Continuous (fun u : Fin n → ℝ => ∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2)) := by
  refine continuous_finsetProd _ fun j _ => ?_
  refine continuous_const.div ?_ (fun u => by positivity)
  exact continuous_const.add ((continuous_apply j).pow 2)

/-- `piPowRegion n` is compact in `ℝ^n × ℝ`. -/
theorem isCompact_piPowRegion (n : ℕ) : IsCompact (piPowRegion n) := by
  let box : Set ((Fin n → ℝ) × ℝ) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc (0 : ℝ) ((4 : ℝ) ^ n)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hsub : piPowRegion n ⊆ box := by
    rintro ⟨u, y⟩ ⟨hu, hy0, hyf⟩
    refine ⟨fun j _ => hu j, hy0, le_trans hyf ?_⟩
    have hprod : ∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2) ≤ ∏ _j : Fin n, (4 : ℝ) := by
      have hgen : ∀ s : Finset (Fin n),
          ∏ j ∈ s, (4 : ℝ) / (1 + (u j) ^ 2) ≤ ∏ _j ∈ s, (4 : ℝ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have h1 : (1 : ℝ) ≤ 1 + (u a) ^ 2 := by nlinarith
          have ha_le : (4 : ℝ) / (1 + (u a) ^ 2) ≤ 4 := div_le_self (by norm_num) h1
          exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
      exact hgen Finset.univ
    simpa using hprod
  have hclosed : IsClosed (piPowRegion n) := by
    have h1 : IsClosed {p : (Fin n → ℝ) × ℝ |
        p.1 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)} :=
      (isClosed_set_pi fun _ _ => isClosed_Icc).preimage continuous_fst
    have h2 : IsClosed {p : (Fin n → ℝ) × ℝ | (0 : ℝ) ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have h3 : IsClosed {p : (Fin n → ℝ) × ℝ | p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2)} :=
      isClosed_le continuous_snd ((continuous_piPowFn n).comp continuous_fst)
    have heq : piPowRegion n =
        {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)} ∩
        ({p : (Fin n → ℝ) × ℝ | (0 : ℝ) ≤ p.2} ∩
         {p : (Fin n → ℝ) × ℝ | p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2)}) := by
      ext ⟨u, y⟩
      simp only [piPowRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left]
    rw [heq]
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

/-- `piPowRegionVec n` is compact in `ℝ^{n+1}`. -/
theorem isCompact_piPowRegionVec (n : ℕ) : IsCompact (piPowRegionVec n) := by
  let hEquiv : (Fin (n + 1) → ℝ) ≃ₜ ((Fin n → ℝ) × ℝ) :=
    { toFun := fun x => (Fin.tail x, x 0)
      invFun := fun p => Fin.cons p.2 p.1
      left_inv := fun x => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun ⟨u, y⟩ => by apply Prod.ext <;> rfl
      continuous_toFun :=
        (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)
      continuous_invFun := continuous_pi fun i => by
        cases i using Fin.cases with
        | zero => exact continuous_snd
        | succ j => exact (continuous_apply j).comp continuous_fst }
  have hpre : piPowRegionVec n = hEquiv ⁻¹' piPowRegion n := by
    rw [piPowRegionVec_eq_preimage_piPowRegion]
    ext x
    simp only [Set.mem_preimage, piPowCoordEquiv_apply]
    rfl
  rw [hpre]
  exact hEquiv.isCompact_preimage.mpr (isCompact_piPowRegion n)

private lemma lintegral_fin_prod (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∀ n : ℕ, (∫⁻ u : Fin n → ℝ, ∏ j : Fin n, g (u j)) = (∫⁻ x : ℝ, g x) ^ n
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, pow_zero, one_mul]
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => (Set.univ : Set ℝ)) by
      ext _; simp]
    simp [volume_pi]
  | n + 1 => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hprod_eq : ∀ p : ℝ × (Fin n → ℝ),
        (∏ j : Fin (n + 1), g (e p j)) = g p.1 * ∏ j : Fin n, g (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    simp_rw [hprod_eq]
    have hfn : Measurable (fun u : Fin n → ℝ => ∏ j : Fin n, g (u j)) :=
      Finset.measurable_prod _ fun j _ => hg.comp (measurable_pi_apply j)
    rw [lintegral_prod_mul hg.aemeasurable hfn.aemeasurable, lintegral_fin_prod g hg n, pow_succ']

private lemma lintegral_Icc_four_div_one_add_sq :
    (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (4 / (1 + t ^ 2))) x) =
      ENNReal.ofReal Real.pi := by
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hint : IntegrableOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Icc 0 1) volume :=
    hcont.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) :=
    Filter.Eventually.of_forall (fun t => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hrew : (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) = (fun t : ℝ => (4 : ℝ) * (1 + t ^ 2)⁻¹) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_inv_one_add_sq,
    Real.arctan_one, Real.arctan_zero]
  ring

/-- Exact Lebesgue volume `volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n)`. -/
theorem volume_piPowRegion (n : ℕ) :
    MeasureTheory.volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n) := by
  have hmeas : MeasurableSet (piPowRegion n) := (isCompact_piPowRegion n).isClosed.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let g : ℝ → ℝ≥0∞ :=
    (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (4 / (1 + t ^ 2)))
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.add (measurable_id.pow_const 2)))).indicator
      measurableSet_Icc
  have hslice : ∀ u : Fin n → ℝ,
      volume (Prod.mk u ⁻¹' piPowRegion n) = ∏ j : Fin n, g (u j) := by
    intro u
    by_cases hu : ∀ j : Fin n, u j ∈ Set.Icc (0 : ℝ) 1
    · have hpre : Prod.mk u ⁻¹' piPowRegion n =
          Set.Icc (0 : ℝ) (∏ j : Fin n, (4 : ℝ) / (1 + (u j) ^ 2)) := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
      rw [hpre, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g, hu j]
    · have hpre : Prod.mk u ⁻¹' piPowRegion n = ∅ := by
        ext y
        simp only [Set.mem_preimage, piPowRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        exact fun h => hu h.1
      rw [hpre, measure_empty]
      push Not at hu
      rcases hu with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])
  simp_rw [hslice]
  rw [lintegral_fin_prod g hg n, lintegral_Icc_four_div_one_add_sq,
    ENNReal.ofReal_pow Real.pi_pos.le]

/-- Exact Lebesgue volume `volume (piPowRegionVec n) = ENNReal.ofReal (Real.pi ^ n)`. -/
theorem volume_piPowRegionVec (n : ℕ) :
    MeasureTheory.volume (piPowRegionVec n) = ENNReal.ofReal (Real.pi ^ n) := by
  rw [piPowRegionVec_eq_preimage_piPowRegion,
    (measurePreserving_piPowCoordEquiv n).measure_preimage_emb (piPowCoordEquiv n).measurableEmbedding,
    volume_piPowRegion]

/-- **Explicit `π^n` Volume Realization:** For every `n : ℕ`, `piPowRegionVec n ⊂ ℝ^{n+1}` is a
concrete `TauCeti` semialgebraic (and `ℚ`-semialgebraic) compact set of exact volume `π^n`,
hence `Real.pi ^ n` is literally a single-volume effective semialgebraic period with
`wanSemialgDeg (Real.pi ^ n : ℂ) ≤ n + 1`. -/
theorem pi_pow_effective_semialgebraic_period (n : ℕ) :
    TauCeti.IsSemialgebraic (piPowRegionVec n) ∧
    IsCompact (piPowRegionVec n) ∧
    volume (piPowRegionVec n) = ENNReal.ofReal (Real.pi ^ n) ∧
    ((Real.pi ^ n : ℝ) : ℂ) ∈ EffectiveSemialgebraicPeriods ∧
    1 ≤ wanSemialgDeg ((Real.pi ^ n : ℝ) : ℂ) ∧
    wanSemialgDeg ((Real.pi ^ n : ℝ) : ℂ) ≤ n + 1 := by
  have hreal : HasRealSingleVolDeg (n + 1) (Real.pi ^ n) := by
    refine ⟨Nat.succ_pos n, piPowRegionVec n, isRatSemialgebraic_piPowRegionVec n, ?_⟩
    rw [abs_of_nonneg (pow_nonneg Real.pi_pos.le n), volume_piPowRegionVec]
  have hmem : ((Real.pi ^ n : ℝ) : ℂ) ∈ EffectiveSemialgebraicPeriods :=
    ⟨⟨n + 1, by rw [Complex.ofReal_re]; exact hreal⟩,
     ⟨1, by rw [Complex.ofReal_im]; exact hasRealSingleVolDeg_zero zero_lt_one⟩⟩
  have hdeg_le : wanSemialgDeg ((Real.pi ^ n : ℝ) : ℂ) ≤ n + 1 :=
    wanSemialgDeg_le_of_hasRealSingleVolDeg
      (by rw [Complex.ofReal_re]; exact hreal)
      (by rw [Complex.ofReal_im]; exact hasRealSingleVolDeg_zero (Nat.succ_pos n))
  have hdeg_ge : 1 ≤ wanSemialgDeg ((Real.pi ^ n : ℝ) : ℂ) := by
    refine le_trans ?_ (le_max_left _ _)
    rw [Complex.ofReal_re]
    exact one_le_wanRealSemialgDeg_of_ne_zero (pow_ne_zero n Real.pi_pos.ne') ⟨n + 1, hreal⟩
  exact ⟨isSemialgebraic_piPowRegionVec n, isCompact_piPowRegionVec n,
    volume_piPowRegionVec n, hmem, hdeg_ge, hdeg_le⟩

theorem pi_mem_effectiveSemialgebraicPeriods_and_deg_le_two :
    (Real.pi : ℂ) ∈ EffectiveSemialgebraicPeriods ∧
    1 ≤ wanSemialgDeg (Real.pi : ℂ) ∧
    wanSemialgDeg (Real.pi : ℂ) ≤ 2 := by
  have h := pi_pow_effective_semialgebraic_period 1
  simpa only [pow_one] using And.intro h.2.2.2.1 h.2.2.2.2

/-! ## 3. Lemma 3.1: Semialgebraic Projection + Tonelli Fiber-Length Reduction -/

/-- Vertical fiber `{y ∈ ℝ | Fin.cons y x ∈ S}` of `S ⊆ ℝ^{m+1}` over `x ∈ ℝ^m`. -/
def semialgFiber {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (x : Fin m → ℝ) : Set ℝ :=
  {y : ℝ | Fin.cons y x ∈ S}

/-- Extended-real fiber length `L(x) = volume {y ∈ ℝ | Fin.cons y x ∈ S}`. -/
def semialgFiberLength {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (x : Fin m → ℝ) : ℝ≥0∞ :=
  volume (semialgFiber S x)

/-- Real-valued fiber length `L(x).toReal`. -/
def semialgFiberLengthReal {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (x : Fin m → ℝ) : ℝ :=
  (semialgFiberLength S x).toReal

/-- **Lemma 3.1 (Semialgebraic Projection + Tonelli Fiber-Length Reduction via `TauCeti`):**
For any bounded `TauCeti.IsSemialgebraic` set `S ⊆ ℝ^{m+1}`, its coordinate projection
`B = Fin.tail '' S ⊆ ℝ^m` is unconditionally `TauCeti.IsSemialgebraic` (via `CAD.Existence`'s
`HasSemialgebraicProjections ℝ`), quantifier-free definable (`QuantifierElimination`), measurable,
and bounded; every vertical fiber is semialgebraic, measurable, and of finite length (vanishing
outside `B`); and the real fiber-length function is integrable on `B` with exact Tonelli identity
`∫ x in B, semialgFiberLengthReal S x = (volume S).toReal`. -/
theorem lemma_3_1_semialgebraic_projection_tonelli {m : ℕ}
    {S : Set (Fin (m + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (hS_bdd : Bornology.IsBounded S) :
    let B : Set (Fin m → ℝ) := Fin.tail '' S
    TauCeti.IsSemialgebraic B ∧
    (∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ Fin m),
      ψ.IsQF ∧ ∀ x : Fin m → ℝ, x ∈ B ↔ ψ.Realize (Sum.elim id x)) ∧
    MeasurableSet B ∧
    Bornology.IsBounded B ∧
    (∀ x : Fin m → ℝ,
      TauCeti.IsSemialgebraic {y : Fin 1 → ℝ | Fin.cons (y 0) x ∈ S} ∧
      MeasurableSet (semialgFiber S x) ∧
      semialgFiberLength S x < ⊤) ∧
    (∀ x : Fin m → ℝ, x ∉ B → semialgFiberLengthReal S x = 0) ∧
    IntegrableOn (semialgFiberLengthReal S) B volume ∧
    Integrable (semialgFiberLengthReal S) volume ∧
    (∫ x in B, semialgFiberLengthReal S x) = (volume S).toReal ∧
    (∫⁻ x in B, semialgFiberLength S x) = volume S := by
  intro B
  -- 1. Tarski–Seidenberg projection via `TauCeti.HasSemialgebraicProjections ℝ` (`CAD.Existence`)
  have hB_sa : TauCeti.IsSemialgebraic B :=
    TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hS
  -- 2. Quantifier-free formula characterization via `TauCeti.isSemialgebraic_iff_exists_isQF`
  have hB_qf : ∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ Fin m),
      ψ.IsQF ∧ ∀ x : Fin m → ℝ, x ∈ B ↔ ψ.Realize (Sum.elim id x) := by
    obtain ⟨ψ, hψ, hEq⟩ := TauCeti.isSemialgebraic_iff_exists_isQF.mp hB_sa
    exact ⟨ψ, hψ, fun x => Set.ext_iff.mp hEq x⟩
  -- 3. Measurability & boundedness of `B` and `S`
  have hS_meas : MeasurableSet S := isSemialgebraic_measurableSet hS
  have hB_meas : MeasurableSet B := isSemialgebraic_measurableSet hB_sa
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : Fin (m + 1) → ℝ)
  have hB_bdd : Bornology.IsBounded B := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)]
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    exact (norm_le_pi_norm z i.succ).trans (hzR.trans (le_max_left R 0))
  -- 4. Vertical fibers are semialgebraic, measurable, and uniformly bounded
  have hfib : ∀ x : Fin m → ℝ,
      TauCeti.IsSemialgebraic {y : Fin 1 → ℝ | Fin.cons (y 0) x ∈ S} ∧
      MeasurableSet (semialgFiber S x) ∧
      semialgFiberLength S x < ⊤ := by
    intro x
    have hsa1 : TauCeti.IsSemialgebraic {y : Fin 1 → ℝ | Fin.cons (y 0) x ∈ S} :=
      hS.preimage_cons_right x
    have hmeas1 : MeasurableSet {y : Fin 1 → ℝ | Fin.cons (y 0) x ∈ S} :=
      isSemialgebraic_measurableSet hsa1
    have hmeas : MeasurableSet (semialgFiber S x) := by
      have hpre : semialgFiber S x =
          (fun y : ℝ => (fun _ : Fin 1 => y)) ⁻¹' {y : Fin 1 → ℝ | Fin.cons (y 0) x ∈ S} := by
        ext y; simp [semialgFiber]
      rw [hpre]
      exact hmeas1.preimage (Measurable.of_eval fun _ => measurable_id)
    have hbdd_fib : Bornology.IsBounded (semialgFiber S x) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨max R 0, fun y hy => ?_⟩
      have hzR : ‖(Fin.cons y x : Fin (m + 1) → ℝ)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
      have hyR : ‖y‖ ≤ R := by
        have h0 := norm_le_pi_norm (Fin.cons y x : Fin (m + 1) → ℝ) 0
        simpa using h0.trans hzR
      simpa [Metric.mem_closedBall, dist_zero_right] using hyR.trans (le_max_left R 0)
    exact ⟨hsa1, hmeas, hbdd_fib.measure_lt_top⟩
  -- 5. Outside `B`, fibers are empty
  have hzero_out : ∀ x : Fin m → ℝ, x ∉ B → semialgFiber S x = ∅ := by
    intro x hx
    ext y
    simp only [semialgFiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    exact hx ⟨Fin.cons y x, hy, by simp⟩
  have hzero_len : ∀ x : Fin m → ℝ, x ∉ B → semialgFiberLength S x = 0 := fun x hx => by
    simp [semialgFiberLength, hzero_out x hx]
  have hzero_real : ∀ x : Fin m → ℝ, x ∉ B → semialgFiberLengthReal S x = 0 := fun x hx => by
    simp [semialgFiberLengthReal, hzero_len x hx]
  -- 6. Tonelli reduction via `piPowCoordEquiv m : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ`
  let S' : Set ((Fin m → ℝ) × ℝ) := (piPowCoordEquiv m).symm ⁻¹' S
  have hS'_meas : MeasurableSet S' := hS_meas.preimage (piPowCoordEquiv m).symm.measurable
  have hS'_vol : volume S' = volume S := by
    have hmp : MeasurePreserving (piPowCoordEquiv m).symm volume volume :=
      (measurePreserving_piPowCoordEquiv m).symm
    exact hmp.measure_preimage_emb (piPowCoordEquiv m).symm.measurableEmbedding S
  have hslice_eq : ∀ x : Fin m → ℝ, Prod.mk x ⁻¹' S' = semialgFiber S x := by
    intro x
    ext y
    have hinv : (piPowCoordEquiv m).symm (x, y) = Fin.cons y x := by
      apply (piPowCoordEquiv m).injective
      rw [(piPowCoordEquiv m).apply_symm_apply, piPowCoordEquiv_apply]
      simp
    simp [S', semialgFiber, hinv]
  have hL_meas : Measurable (semialgFiberLength S) := by
    have h1 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS'_meas
    convert h1 using 1
    funext x
    simp [semialgFiberLength, hslice_eq x]
  have hlint_all : (∫⁻ x : Fin m → ℝ, semialgFiberLength S x) = volume S := by
    rw [← hS'_vol, Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hS'_meas]
    congr 1
    funext x
    simp [semialgFiberLength, hslice_eq x]
  have hlint_B : (∫⁻ x in B, semialgFiberLength S x) = volume S := by
    rw [← hlint_all, ← MeasureTheory.lintegral_indicator hB_meas]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_len x hx]
  have hlint_ne_top : (∫⁻ x : Fin m → ℝ, semialgFiberLength S x) ≠ ⊤ := by
    rw [hlint_all]
    exact hS_bdd.measure_lt_top.ne
  have hint_all : Integrable (semialgFiberLengthReal S) volume :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top hL_meas.aemeasurable hlint_ne_top
  have hint_B : IntegrableOn (semialgFiberLengthReal S) B volume := hint_all.integrableOn
  have hae_fin : ∀ᵐ x : Fin m → ℝ, semialgFiberLength S x < ⊤ :=
    Filter.Eventually.of_forall (fun x => (hfib x).2.2)
  have hint_eq_all : (∫ x : Fin m → ℝ, semialgFiberLengthReal S x) = (volume S).toReal := by
    have h2 := MeasureTheory.integral_toReal hL_meas.aemeasurable hae_fin
    rw [hlint_all] at h2
    exact h2
  have hint_eq_B : (∫ x in B, semialgFiberLengthReal S x) = (volume S).toReal := by
    rw [← hint_eq_all, ← MeasureTheory.integral_indicator hB_meas]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_real x hx]
  exact ⟨hB_sa, hB_qf, hB_meas, hB_bdd, hfib, hzero_real, hint_B, hint_all, hint_eq_B, hlint_B⟩

/-- **Lemma 3.1 (Multi-Coordinate Block Projection):** Projecting a bounded
`TauCeti.IsSemialgebraic` set `S ⊆ (Fin k ⊕ Fin m) → ℝ` onto `Fin m → ℝ` yields a bounded
`TauCeti.IsSemialgebraic` base `B` (via `TauCeti.IsSemialgebraic.image_comp_inr`) and the exact
Tonelli block-fiber integration identity. -/
theorem lemma_3_1_semialgebraic_block_projection_tonelli {k m : ℕ}
    {S : Set (Fin k ⊕ Fin m → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (hS_bdd : Bornology.IsBounded S) :
    let B : Set (Fin m → ℝ) := (fun z : Fin k ⊕ Fin m → ℝ => z ∘ Sum.inr) '' S
    let F : (Fin m → ℝ) → ℝ≥0∞ := fun x => volume {y : Fin k → ℝ | Sum.elim y x ∈ S}
    TauCeti.IsSemialgebraic B ∧
    MeasurableSet B ∧
    (∫⁻ x in B, F x) = volume S ∧
    (∫ x in B, (F x).toReal) = (volume S).toReal := by
  intro B F
  have hB_sa : TauCeti.IsSemialgebraic B := hS.image_comp_inr
  have hS_meas : MeasurableSet S := isSemialgebraic_measurableSet hS
  have hB_meas : MeasurableSet B := isSemialgebraic_measurableSet hB_sa
  let e : (Fin k ⊕ Fin m → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin k → ℝ)) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ)).trans MeasurableEquiv.prodComm
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.Measure.measurePreserving_swap).comp
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ))
  let S' : Set ((Fin m → ℝ) × (Fin k → ℝ)) := e.symm ⁻¹' S
  have hS'_meas : MeasurableSet S' := hS_meas.preimage e.symm.measurable
  have hS'_vol : volume S' = volume S :=
    he_mp.symm.measure_preimage_emb e.symm.measurableEmbedding S
  have hslice : ∀ x : Fin m → ℝ, Prod.mk x ⁻¹' S' = {y : Fin k → ℝ | Sum.elim y x ∈ S} := by
    intro x
    ext y
    have hinv : e.symm (x, y) = Sum.elim y x := by
      ext (i | j) <;> rfl
    simp [S', hinv]
  have hF_meas : Measurable F := by
    have h1 := measurable_measure_prodMk_left (ν := (volume : Measure (Fin k → ℝ))) hS'_meas
    convert h1 using 1
    funext x
    simp [F, hslice x]
  have hzero_out : ∀ x : Fin m → ℝ, x ∉ B → F x = 0 := by
    intro x hx
    have hemp : {y : Fin k → ℝ | Sum.elim y x ∈ S} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hx ⟨Sum.elim y x, hy, by ext j; simp⟩
    simp [F, hemp]
  have hlint_all : (∫⁻ x : Fin m → ℝ, F x) = volume S := by
    rw [← hS'_vol, Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hS'_meas]
    simp_rw [F, hslice]
  have hlint_B : (∫⁻ x in B, F x) = volume S := by
    rw [← hlint_all, ← MeasureTheory.lintegral_indicator hB_meas]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  have hae_fin : ∀ᵐ x : Fin m → ℝ, F x < ⊤ := by
    refine MeasureTheory.ae_lt_top hF_meas ?_
    rw [hlint_all]
    exact hS_bdd.measure_lt_top.ne
  have hint_all : (∫ x : Fin m → ℝ, (F x).toReal) = (volume S).toReal := by
    have h2 := MeasureTheory.integral_toReal hF_meas.aemeasurable hae_fin
    rw [hlint_all] at h2
    exact h2
  have hint_B : (∫ x in B, (F x).toReal) = (volume S).toReal := by
    rw [← hint_all, ← MeasureTheory.integral_indicator hB_meas]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  exact ⟨hB_sa, hB_meas, hlint_B, hint_B⟩

/-! ### Semialgebraicity of the Fiber-Length Function via `TauCeti` CAD -/

private lemma isSemialgebraicOn_pair_fin1 {m : ℕ} {C : Set (Fin m → ℝ)}
    {f g : (Fin m → ℝ) → (Fin 1 → ℝ)}
    (hf : TauCeti.IsSemialgebraicOn f C) (hg : TauCeti.IsSemialgebraicOn g C) :
    TauCeti.IsSemialgebraicOn
      (fun (x : Fin m → ℝ) (j : Fin 2) => if j = 0 then f x 0 else g x 0) C := by
  rw [TauCeti.isSemialgebraicOn_def]
  refine ⟨hf.isSemialgebraic, ?_⟩
  let m0 : Fin m ⊕ Fin 1 → Fin m ⊕ Fin 2 := Sum.map id (fun _ => (0 : Fin 2))
  let m1 : Fin m ⊕ Fin 1 → Fin m ⊕ Fin 2 := Sum.map id (fun _ => (1 : Fin 2))
  have hgraph : Equiv.sumArrowEquivProdArrow (Fin m) (Fin 2) ℝ ⁻¹'
      C.graphOn (fun (x : Fin m → ℝ) (j : Fin 2) => if j = 0 then f x 0 else g x 0) =
      ((fun p : Fin m ⊕ Fin 2 → ℝ => p ∘ m0) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹' C.graphOn f)) ∩
      ((fun p : Fin m ⊕ Fin 2 → ℝ => p ∘ m1) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹' C.graphOn g)) := by
    ext p
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, Set.mem_inter_iff,
      Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn,
      Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    have hm0l : (p ∘ m0) ∘ Sum.inl = p ∘ Sum.inl := rfl
    have hm1l : (p ∘ m1) ∘ Sum.inl = p ∘ Sum.inl := rfl
    rw [hm0l, hm1l]
    constructor
    · rintro ⟨hC, hval⟩
      refine ⟨⟨hC, funext fun i => ?_⟩, ⟨hC, funext fun i => ?_⟩⟩
      · have h0 := congrFun hval 0
        simpa [Fin.eq_zero i, m0] using h0
      · have h1 := congrFun hval 1
        simpa [Fin.eq_zero i, m1] using h1
    · rintro ⟨⟨hC, h0⟩, ⟨_, h1⟩⟩
      refine ⟨hC, funext fun j => ?_⟩
      fin_cases j
      · simpa [m0] using congrFun h0 0
      · simpa [m1] using congrFun h1 0
  rw [hgraph]
  exact (hf.graph.preimage_comp m0).inter (hg.graph.preimage_comp m1)

private lemma isSemialgebraicOn_add_fin1 {m : ℕ} {C : Set (Fin m → ℝ)}
    {f g : (Fin m → ℝ) → (Fin 1 → ℝ)}
    (hf : TauCeti.IsSemialgebraicOn f C) (hg : TauCeti.IsSemialgebraicOn g C) :
    TauCeti.IsSemialgebraicOn (fun (x : Fin m → ℝ) (_ : Fin 1) => f x 0 + g x 0) C := by
  have hpair := isSemialgebraicOn_pair_fin1 hf hg
  have hadd : TauCeti.IsSemialgebraicMap
      (fun (v : Fin 2 → ℝ) (_ : Fin 1) => MvPolynomial.eval v (MvPolynomial.X 0 + MvPolynomial.X 1)) :=
    TauCeti.isSemialgebraicMap_eval _
  have hcomp := (hadd.isSemialgebraicOn TauCeti.isSemialgebraic_univ).comp hpair (Set.subset_univ _)
  exact hcomp.congr fun x _ => by ext _; simp

private lemma isSemialgebraicOn_sub_fin1 {m : ℕ} {C : Set (Fin m → ℝ)}
    {f g : (Fin m → ℝ) → (Fin 1 → ℝ)}
    (hf : TauCeti.IsSemialgebraicOn f C) (hg : TauCeti.IsSemialgebraicOn g C) :
    TauCeti.IsSemialgebraicOn (fun (x : Fin m → ℝ) (_ : Fin 1) => f x 0 - g x 0) C := by
  have hpair := isSemialgebraicOn_pair_fin1 hf hg
  have hsub : TauCeti.IsSemialgebraicMap
      (fun (v : Fin 2 → ℝ) (_ : Fin 1) => MvPolynomial.eval v (MvPolynomial.X 0 - MvPolynomial.X 1)) :=
    TauCeti.isSemialgebraicMap_eval _
  have hcomp := (hsub.isSemialgebraicOn TauCeti.isSemialgebraic_univ).comp hpair (Set.subset_univ _)
  exact hcomp.congr fun x _ => by ext _; simp

private lemma isSemialgebraicOn_finset_sum_fin1 {m : ℕ} {ι : Type*} (J : Finset ι)
    {C : Set (Fin m → ℝ)} (hC : TauCeti.IsSemialgebraic C)
    (F : ι → (Fin m → ℝ) → (Fin 1 → ℝ))
    (hF : ∀ j ∈ J, TauCeti.IsSemialgebraicOn (F j) C) :
    TauCeti.IsSemialgebraicOn (fun (x : Fin m → ℝ) (_ : Fin 1) => ∑ j ∈ J, F j x 0) C := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa using TauCeti.isSemialgebraicOn_const (fun _ : Fin 1 => (0 : ℝ)) hC
  | insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact (isSemialgebraicOn_add_fin1 h1 h2).congr fun x _ => by
      ext _
      simp [Finset.sum_insert ha]

private lemma isSemialgebraicOn_stack_section {m k : ℕ} {C : Set (Fin m → ℝ)}
    {θ : Fin k → C → ℝ} (hC : TauCeti.IsSemialgebraic C)
    (hθ : TauCeti.IsSemialgebraicStack C θ) (i : Fin k) :
    TauCeti.IsSemialgebraicOn
      (fun (x : Fin m → ℝ) (_ : Fin 1) =>
        open scoped Classical in if h : x ∈ C then θ i ⟨x, h⟩ else 0) C := by
  classical
  rw [TauCeti.isSemialgebraicOn_def]
  refine ⟨hC, ?_⟩
  let idxMap : Fin (m + 1) → Fin m ⊕ Fin 1 := Fin.cases (Sum.inr 0) Sum.inl
  have hgraph : Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹'
      C.graphOn (fun (x : Fin m → ℝ) (_ : Fin 1) => if h : x ∈ C then θ i ⟨x, h⟩ else 0) =
      (fun p : Fin m ⊕ Fin 1 → ℝ => p ∘ idxMap) ⁻¹'
        (TauCeti.cylinder C '' TauCeti.sectionSet θ i) := by
    ext p
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, Set.mem_preimage,
      TauCeti.mem_image_cylinder]
    have htail : Fin.tail (p ∘ idxMap) = p ∘ Sum.inl := by
      ext j; rfl
    have hzero : (p ∘ idxMap) 0 = p (Sum.inr 0) := rfl
    simp only [htail, hzero, TauCeti.mem_sectionSet, funext_iff, Fin.forall_fin_one,
      Function.comp_apply]
    constructor
    · rintro ⟨hxC, hval⟩
      refine ⟨hxC, ?_⟩
      simpa [hxC] using hval
    · rintro ⟨hxC, hval⟩
      refine ⟨hxC, ?_⟩
      simpa [hxC] using hval
  rw [hgraph]
  exact (hθ.isSemialgebraic_sectionSet i).preimage_comp idxMap

/-- **Lemma 3.1 (Semialgebraicity of the Fiber-Length Function via `TauCeti` CAD):**
For any bounded `TauCeti.IsSemialgebraic` set `S ⊆ ℝ^{m+1}`, the real fiber-length function
`x ↦ (volume {y ∈ ℝ | Fin.cons y x ∈ S}).toReal` is *itself* unconditionally a
`TauCeti.IsSemialgebraicMap` (with semialgebraic, quantifier-free-definable graph over `ℝ^m`),
proved directly from `TauCeti.exists_isCAD_signInvariant` by expressing the fiber length on each
base cell of an adapted cylindrical algebraic decomposition as a finite sum of consecutive
semialgebraic stack-section differences `θ_j(x) - θ_{j-1}(x)`. -/
theorem isSemialgebraicMap_semialgFiberLengthReal {m : ℕ}
    {S : Set (Fin (m + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (hS_bdd : Bornology.IsBounded S) :
    TauCeti.IsSemialgebraicMap
      (fun (x : Fin m → ℝ) (_ : Fin 1) => semialgFiberLengthReal S x) := by
  classical
  obtain ⟨r, p, Φ, rfl⟩ := hS.exists_eq_setOf_sign_eval
  set Sset : Set (Fin (m + 1) → ℝ) := {y | Φ fun i => SignType.sign (MvPolynomial.eval y (p i))}
  obtain ⟨𝒞, h𝒞, hp⟩ := TauCeti.exists_isCAD_signInvariant (Finset.univ.image p)
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : Fin (m + 1) → ℝ)
  -- Match the inductive `IsCAD (m + 1) 𝒞` constructor into base CAD `𝒟` and stacks `θ`
  cases h𝒞 with
  | @succ _ 𝒟 k θ h𝒟 hθ =>
    -- Every cell of `𝒞` meeting `Sset` is contained in `Sset` by sign-invariance of `p`
    have hcell_sub : ∀ {E : Set (Fin (m + 1) → ℝ)},
        E ∈ ⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C) →
        ∀ {y : Fin (m + 1) → ℝ}, y ∈ E → y ∈ Sset → E ⊆ Sset := by
      intro E hE y hyE hyS z hzE
      have hsign : ∀ i : Fin r,
          SignType.sign (MvPolynomial.eval z (p i)) =
          SignType.sign (MvPolynomial.eval y (p i)) := fun i => by
        obtain ⟨ε, hε⟩ := TauCeti.signInvariant_iff_exists.mp
          (hp (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE)
        rw [hε z hzE, hε y hyE]
      show Φ fun i => SignType.sign (MvPolynomial.eval z (p i))
      have hfun : (fun i => SignType.sign (MvPolynomial.eval z (p i))) =
          (fun i => SignType.sign (MvPolynomial.eval y (p i))) := funext hsign
      rw [hfun]
      exact hyS
    -- Show `semialgFiberLengthReal Sset` is `IsSemialgebraicOn` on each base cell `C ∈ 𝒟`
    have hOnCell : ∀ C ∈ 𝒟,
        TauCeti.IsSemialgebraicOn
          (fun (x : Fin m → ℝ) (_ : Fin 1) => semialgFiberLengthReal Sset x) C := by
      intro C hC
      have hC_sa : TauCeti.IsSemialgebraic C := h𝒟.isSemialgebraic hC
      have hstack : TauCeti.IsSemialgebraicStack C (θ C) := hθ C hC
      obtain ⟨x₀, hx₀⟩ := (h𝒟.isConnected hC).nonempty
      let J : Finset (Fin (k C + 1)) :=
        Finset.univ.filter fun j => TauCeti.cylinder C '' TauCeti.sectorSet (θ C) j ⊆ Sset
      -- Unbounded sectors `j = 0` and `j = k C` cannot lie in bounded `Sset`
      have hJ_bounds : ∀ j ∈ J, 0 < j.1 ∧ j.1 < k C := by
        intro j hj
        have hj_sub : TauCeti.cylinder C '' TauCeti.sectorSet (θ C) j ⊆ Sset :=
          (Finset.mem_filter.mp hj).2
        set M : ℝ := max R 0 + 1 + ∑ i : Fin (k C), |θ C i ⟨x₀, hx₀⟩|
        have hM_pos : 0 < M := by
          have hsum_nn : 0 ≤ ∑ i : Fin (k C), |θ C i ⟨x₀, hx₀⟩| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith [le_max_right R 0]
        have hM_gt_R : R < M := by
          have hsum_nn : 0 ≤ ∑ i : Fin (k C), |θ C i ⟨x₀, hx₀⟩| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith [le_max_left R 0, le_max_right R 0]
        have hM_gt_abs : ∀ i : Fin (k C), |θ C i ⟨x₀, hx₀⟩| < M := by
          intro i
          have hle : |θ C i ⟨x₀, hx₀⟩| ≤ ∑ l : Fin (k C), |θ C l ⟨x₀, hx₀⟩| :=
            Finset.single_le_sum (f := fun l : Fin (k C) => |θ C l ⟨x₀, hx₀⟩|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          linarith [le_max_right R 0]
        constructor
        · by_contra h0
          have hj0 : j.1 = 0 := by omega
          have hmem_sec : (⟨x₀, hx₀⟩, -M) ∈ TauCeti.sectorSet (θ C) j := by
            rw [TauCeti.mem_sectorSet]
            refine ⟨fun i hi => by exfalso; exact absurd hi (by intro h; have : i.1 < j.1 := h; omega),
              fun i _ => ?_⟩
            have := (abs_lt.mp (hM_gt_abs i)).1
            linarith
          have hmem_S : Fin.cons (-M) x₀ ∈ Sset :=
            hj_sub ⟨(⟨x₀, hx₀⟩, -M), hmem_sec, TauCeti.cylinder_def _⟩
          have hnorm : ‖(Fin.cons (-M) x₀ : Fin (m + 1) → ℝ)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_S
          have h0_le : |-M| ≤ R := by
            have := norm_le_pi_norm (Fin.cons (-M) x₀ : Fin (m + 1) → ℝ) 0
            simpa [Real.norm_eq_abs] using this.trans hnorm
          rw [abs_neg, abs_of_pos hM_pos] at h0_le
          linarith
        · by_contra htop
          have hjk : j.1 = k C := by omega
          have hmem_sec : (⟨x₀, hx₀⟩, M) ∈ TauCeti.sectorSet (θ C) j := by
            rw [TauCeti.mem_sectorSet]
            refine ⟨fun i _ => (abs_lt.mp (hM_gt_abs i)).2,
              fun i hi => by exfalso; have : j.1 ≤ i.1 := hi; omega⟩
          have hmem_S : Fin.cons M x₀ ∈ Sset :=
            hj_sub ⟨(⟨x₀, hx₀⟩, M), hmem_sec, TauCeti.cylinder_def _⟩
          have hnorm : ‖(Fin.cons M x₀ : Fin (m + 1) → ℝ)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_S
          have h0_le : |M| ≤ R := by
            have := norm_le_pi_norm (Fin.cons M x₀ : Fin (m + 1) → ℝ) 0
            simpa [Real.norm_eq_abs] using this.trans hnorm
          rw [abs_of_pos hM_pos] at h0_le
          linarith
      -- Extended section functions `θExt i` on `Fin m → ℝ`
      let θExt : Fin (k C) → (Fin m → ℝ) → (Fin 1 → ℝ) :=
        fun i x _ => if h : x ∈ C then θ C i ⟨x, h⟩ else 0
      have hθExt_sa : ∀ i : Fin (k C), TauCeti.IsSemialgebraicOn (θExt i) C :=
        fun i => isSemialgebraicOn_stack_section hC_sa hstack i
      -- For each `j : Fin (k C + 1)`, define the sector-width function `width j`
      let width : Fin (k C + 1) → (Fin m → ℝ) → (Fin 1 → ℝ) := fun j =>
        if h : 0 < j.1 ∧ j.1 < k C then
          fun x _ => θExt ⟨j.1, h.2⟩ x 0 - θExt ⟨j.1 - 1, by omega⟩ x 0
        else
          fun _ _ => 0
      have hwidth_sa : ∀ j ∈ J, TauCeti.IsSemialgebraicOn (width j) C := by
        intro j hj
        have hbd := hJ_bounds j hj
        have hw_eq : width j = fun x _ => θExt ⟨j.1, hbd.2⟩ x 0 - θExt ⟨j.1 - 1, by omega⟩ x 0 := by
          dsimp only [width]
          split_ifs
          rfl
        rw [hw_eq]
        exact isSemialgebraicOn_sub_fin1 (hθExt_sa _) (hθExt_sa _)
      have hsum_sa : TauCeti.IsSemialgebraicOn
          (fun (x : Fin m → ℝ) (_ : Fin 1) => ∑ j ∈ J, width j x 0) C :=
        isSemialgebraicOn_finset_sum_fin1 J hC_sa width hwidth_sa
      -- Show `semialgFiberLengthReal Sset x = ∑ j ∈ J, width j x 0` for all `x ∈ C`
      refine hsum_sa.congr fun x hxC => ?_
      ext _
      simp only
      let secSlice : Fin (k C + 1) → Set ℝ := fun j => {y : ℝ | (⟨x, hxC⟩, y) ∈ TauCeti.sectorSet (θ C) j}
      let pts : Set ℝ := Set.range fun i : Fin (k C) => θ C i ⟨x, hxC⟩
      have hmono : ∀ u : C, Monotone fun i => θ C i u := fun u => (hstack.strictMono u).monotone
      have hsec_eq : ∀ (j : Fin (k C + 1)) (hj : j ∈ J),
          secSlice j = Set.Ioo (θ C ⟨j.1 - 1, by have := (hJ_bounds j hj).2; omega⟩ ⟨x, hxC⟩)
            (θ C ⟨j.1, (hJ_bounds j hj).2⟩ ⟨x, hxC⟩) := by
        intro j hj
        have hbd := hJ_bounds j hj
        ext y
        simp only [secSlice, Set.mem_ofPred_eq, Set.mem_Ioo,
          TauCeti.mem_sectorSet_iff_of_monotone hmono]
        constructor
        · rintro ⟨hlo, hhi⟩
          exact ⟨hlo ⟨j.1 - 1, by omega⟩ (Fin.ext (by dsimp; omega)),
            hhi ⟨j.1, hbd.2⟩ (Fin.ext rfl)⟩
        · rintro ⟨hlo, hhi⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hi_eq : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by
              have hval : i.1 + 1 = j.1 := congrArg Fin.val hi
              change i.1 = j.1 - 1
              omega)
            rw [hi_eq]; exact hlo
          · have hi_eq : i = ⟨j.1, hbd.2⟩ := Fin.ext (by
              have hval : i.1 = j.1 := congrArg Fin.val hi
              exact hval)
            rw [hi_eq]; exact hhi
      have hsub_lo : (⋃ j ∈ J, secSlice j) ⊆ semialgFiber Sset x := by
        intro y hy
        simp only [Set.mem_iUnion, exists_prop] at hy
        rcases hy with ⟨j, hj, hyj⟩
        exact (Finset.mem_filter.mp hj).2 ⟨(⟨x, hxC⟩, y), hyj, TauCeti.cylinder_def _⟩
      have hsub_hi : semialgFiber Sset x ⊆ (⋃ j ∈ J, secSlice j) ∪ pts := by
        intro y hyS
        have hcov := TauCeti.iUnion_sectionSet_union_iUnion_sectorSet hmono
        have hmem_univ : (⟨x, hxC⟩, y) ∈ (Set.univ : Set (C × ℝ)) := Set.mem_univ _
        rw [← hcov] at hmem_univ
        rcases hmem_univ with hsec | hsect
        · rw [Set.mem_iUnion] at hsec
          rcases hsec with ⟨i, hi⟩
          exact Or.inr ⟨i, TauCeti.mem_sectionSet.mp hi⟩
        · rw [Set.mem_iUnion] at hsect
          rcases hsect with ⟨j, hj⟩
          have hcell_mem : TauCeti.cylinder C '' TauCeti.sectorSet (θ C) j ∈
              ⋃ C' ∈ 𝒟, TauCeti.stackCells C' (θ C') :=
            Set.mem_iUnion₂.mpr ⟨C, hC, TauCeti.mem_stackCells.mpr (Or.inr ⟨j, rfl⟩)⟩
          have hj_sub : TauCeti.cylinder C '' TauCeti.sectorSet (θ C) j ⊆ Sset :=
            hcell_sub hcell_mem ⟨(⟨x, hxC⟩, y), hj, TauCeti.cylinder_def _⟩ hyS
          exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sub⟩, hj⟩)
      have hpts_zero : volume pts = 0 := (Set.finite_range _).measure_zero volume
      have hvol_eq : volume (semialgFiber Sset x) = volume (⋃ j ∈ J, secSlice j) := by
        apply le_antisymm _ (measure_mono hsub_lo)
        calc volume (semialgFiber Sset x)
            ≤ volume ((⋃ j ∈ J, secSlice j) ∪ pts) := measure_mono hsub_hi
          _ ≤ volume (⋃ j ∈ J, secSlice j) + volume pts := measure_union_le _ _
          _ = volume (⋃ j ∈ J, secSlice j) := by simp [hpts_zero]
      have hdisj : (J : Set (Fin (k C + 1))).PairwiseDisjoint secSlice := by
        intro j₁ _ j₂ _ hne
        change Disjoint (secSlice j₁) (secSlice j₂)
        rw [Set.disjoint_left]
        intro y h1 h2
        exact Set.disjoint_left.mp (TauCeti.pairwise_disjoint_sectorSet (θ C) hne) h1 h2
      have hmeas_sec : ∀ j ∈ J, MeasurableSet (secSlice j) := fun j hj => by
        rw [hsec_eq j hj]; exact measurableSet_Ioo
      have hvol_sum : volume (⋃ j ∈ J, secSlice j) =
          ∑ j ∈ J, ENNReal.ofReal (width j x 0) := by
        rw [MeasureTheory.measure_biUnion_finset hdisj hmeas_sec]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hbd := hJ_bounds j hj
        rw [hsec_eq j hj, Real.volume_Ioo]
        congr 1
        simp only [width, θExt, hbd, hxC, and_self, ↓reduceDIte]
      have hwidth_nn : ∀ j ∈ J, 0 ≤ width j x 0 := by
        intro j hj
        have hbd := hJ_bounds j hj
        have hlt_θ : θ C ⟨j.1 - 1, by omega⟩ ⟨x, hxC⟩ < θ C ⟨j.1, hbd.2⟩ ⟨x, hxC⟩ :=
          hstack.strictMono ⟨x, hxC⟩ (by change j.1 - 1 < j.1; omega)
        simp only [width, θExt, hbd, hxC, and_self, ↓reduceDIte]
        linarith
      rw [semialgFiberLengthReal, semialgFiberLength, hvol_eq, hvol_sum,
        ← ENNReal.ofReal_sum_of_nonneg hwidth_nn,
        ENNReal.toReal_ofReal (Finset.sum_nonneg hwidth_nn)]
    -- Glue the `IsSemialgebraicOn` graphs across the finite partition `𝒟` of `Fin m → ℝ`
    rw [TauCeti.isSemialgebraicMap_def]
    have hgraph_univ :
        Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹'
          Set.univ.graphOn (fun (x : Fin m → ℝ) (_ : Fin 1) => semialgFiberLengthReal Sset x) =
        ⋃ C ∈ 𝒟,
          Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹'
            C.graphOn (fun (x : Fin m → ℝ) (_ : Fin 1) => semialgFiberLengthReal Sset x) := by
      ext p
      simp only [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, Set.mem_univ, true_and,
        Set.mem_iUnion, exists_prop]
      constructor
      · intro hval
        obtain ⟨C, ⟨hC, hxC⟩, -⟩ := h𝒟.isPartition.2 (p ∘ Sum.inl)
        exact ⟨C, hC, hxC, hval⟩
      · rintro ⟨_, _, _, hval⟩
        exact hval
    rw [hgraph_univ]
    exact TauCeti.IsSemialgebraic.biUnion h𝒟.finite fun C hC => (hOnCell C hC).graph

/-- **Quantifier-Free Definability of the Fiber-Length Function Graph:**
The graph of `x ↦ semialgFiberLengthReal S x` over `ℝ^m` is defined by a quantifier-free
first-order formula of ordered rings with real parameters via `TauCeti.QuantifierElimination`. -/
theorem exists_isQF_graph_semialgFiberLengthReal {m : ℕ}
    {S : Set (Fin (m + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (hS_bdd : Bornology.IsBounded S) :
    ∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ (Fin m ⊕ Fin 1)),
      ψ.IsQF ∧ ∀ (x : Fin m → ℝ) (t : ℝ),
        semialgFiberLengthReal S x = t ↔
          ψ.Realize (Sum.elim id (Sum.elim x fun _ => t)) := by
  have hmap := isSemialgebraicMap_semialgFiberLengthReal hS hS_bdd
  have hgraph_sa : TauCeti.IsSemialgebraic
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) ℝ ⁻¹'
        Set.univ.graphOn (fun (x : Fin m → ℝ) (_ : Fin 1) => semialgFiberLengthReal S x)) :=
    TauCeti.isSemialgebraicMap_def.mp hmap
  obtain ⟨ψ, hψ, hEq⟩ := TauCeti.isSemialgebraic_iff_exists_isQF.mp hgraph_sa
  refine ⟨ψ, hψ, fun x t => ?_⟩
  have hmem := Set.ext_iff.mp hEq (Sum.elim x fun _ => t)
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn] at hmem
  simpa [funext_iff, Fin.forall_fin_one, Function.comp_def] using hmem

/-! ## 4. Lemma 4.2: Nearest-Point Projection Semialgebraicity & Tubular Neighborhood -/

/-- Squared Euclidean distance on coordinate space `Fin n → ℝ`. -/
def sqDistCoord {n : ℕ} (y x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - x i) ^ 2

/-- The nearest-point relation `{(y, x) ∈ ℝ^n × ℝ^n | x ∈ M ∧ ∀ z ∈ M, d(y, x)^2 ≤ d(y, z)^2}`,
encoded in `Fin n ⊕ Fin n → ℝ`. -/
def nearestPointRel {n : ℕ} (M : Set (Fin n → ℝ)) : Set (Fin n ⊕ Fin n → ℝ) :=
  {p | p ∘ Sum.inr ∈ M ∧ ∀ z ∈ M, sqDistCoord (p ∘ Sum.inl) (p ∘ Sum.inr) ≤ sqDistCoord (p ∘ Sum.inl) z}

/-- The locus of ambient points `y ∈ ℝ^n` having a unique nearest point in `M`. -/
def uniqueNearestLocus {n : ℕ} (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∃! x : Fin n → ℝ, Sum.elim y x ∈ nearestPointRel M}

/-- The open Euclidean `ε`-neighborhood of `M ⊆ ℝ^n` in coordinate form. -/
def tubularEpsNbhd {n : ℕ} (M : Set (Fin n → ℝ)) (ε : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ x ∈ M, sqDistCoord y x < ε ^ 2}

/-- **Lemma 4.2 (Part A — Quantifier Elimination for Nearest-Point Minimization):**
For any `TauCeti.IsSemialgebraic` set `M ⊆ ℝ^n`, the nearest-point relation `nearestPointRel M`
is `TauCeti.IsSemialgebraic` (eliminating `∀ z ∈ M, d(y, x)^2 ≤ d(y, z)^2`) and is defined by a
quantifier-free first-order formula of ordered rings with parameters in `ℝ`. -/
theorem isSemialgebraic_nearestPointRel {n : ℕ} {M : Set (Fin n → ℝ)}
    (hM : TauCeti.IsSemialgebraic M) :
    TauCeti.IsSemialgebraic (nearestPointRel M) ∧
    ∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ (Fin n ⊕ Fin n)),
      ψ.IsQF ∧ ∀ p : Fin n ⊕ Fin n → ℝ,
        p ∈ nearestPointRel M ↔ ψ.Realize (Sum.elim id p) := by
  let polyCloser : MvPolynomial (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
    ∑ i : Fin n, (MvPolynomial.X (Sum.inr (Sum.inl i)) - MvPolynomial.X (Sum.inl i)) ^ 2
  let polyCurr : MvPolynomial (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
    ∑ i : Fin n, (MvPolynomial.X (Sum.inr (Sum.inl i)) - MvPolynomial.X (Sum.inr (Sum.inr i))) ^ 2
  let closerTriples : Set (Fin n ⊕ (Fin n ⊕ Fin n) → ℝ) :=
    ((fun q : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ => q ∘ Sum.inl) ⁻¹' M) ∩
    {q | MvPolynomial.eval q polyCloser < MvPolynomial.eval q polyCurr}
  have hcloser_sa : TauCeti.IsSemialgebraic closerTriples :=
    (hM.preimage_comp Sum.inl).inter (TauCeti.isSemialgebraic_eval_lt polyCloser polyCurr)
  have hproj_sa : TauCeti.IsSemialgebraic
      ((fun q : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ => q ∘ Sum.inr) '' closerTriples) :=
    hcloser_sa.image_comp_inr
  have hrel_eq : nearestPointRel M =
      ((fun p : Fin n ⊕ Fin n → ℝ => p ∘ Sum.inr) ⁻¹' M) ∩
      ((fun q : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ => q ∘ Sum.inr) '' closerTriples)ᶜ := by
    ext p
    simp only [nearestPointRel, closerTriples, polyCloser, polyCurr, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro hmin q ⟨hqM, hlt⟩ hqp
      have h1 : sqDistCoord (p ∘ Sum.inl) (q ∘ Sum.inl) < sqDistCoord (p ∘ Sum.inl) (p ∘ Sum.inr) := by
        simpa [sqDistCoord, ← hqp, Function.comp] using hlt
      exact not_lt_of_ge (hmin (q ∘ Sum.inl) hqM) h1
    · intro hno z hzM
      by_contra hlt
      push Not at hlt
      refine hno (Sum.elim z p) ⟨by simpa [Function.comp] using hzM, ?_⟩ (by ext i; rfl)
      simpa [sqDistCoord, Function.comp] using hlt
  have hrel_sa : TauCeti.IsSemialgebraic (nearestPointRel M) := by
    rw [hrel_eq]
    exact (hM.preimage_comp Sum.inr).inter hproj_sa.compl
  obtain ⟨ψ, hψ, hEq⟩ := TauCeti.isSemialgebraic_iff_exists_isQF.mp hrel_sa
  exact ⟨hrel_sa, ⟨ψ, hψ, fun p => Set.ext_iff.mp hEq p⟩⟩

/-- The unique-nearest-point locus of any `TauCeti.IsSemialgebraic` set `M ⊆ ℝ^n` is
`TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_uniqueNearestLocus {n : ℕ} {M : Set (Fin n → ℝ)}
    (hM : TauCeti.IsSemialgebraic M) :
    TauCeti.IsSemialgebraic (uniqueNearestLocus M) := by
  have hrel_sa : TauCeti.IsSemialgebraic (nearestPointRel M) :=
    (isSemialgebraic_nearestPointRel hM).1
  let hasNearest : Set (Fin n → ℝ) :=
    (fun p : Fin n ⊕ Fin n → ℝ => p ∘ Sum.inl) '' nearestPointRel M
  have hhas_sa : TauCeti.IsSemialgebraic hasNearest := hrel_sa.image_comp_inl
  let map1 : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => Sum.inr i) (fun i => Sum.inl (Sum.inl i))
  let map2 : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => Sum.inr i) (fun i => Sum.inl (Sum.inr i))
  let neqSet : Set ((Fin n ⊕ Fin n) ⊕ Fin n → ℝ) :=
    ⋃ i : Fin n, {q | MvPolynomial.eval q
      (MvPolynomial.X (Sum.inl (Sum.inl i)) - MvPolynomial.X (Sum.inl (Sum.inr i))) ≠ 0}
  have hneq_sa : TauCeti.IsSemialgebraic neqSet :=
    TauCeti.IsSemialgebraic.iUnion fun i => TauCeti.isSemialgebraic_eval_ne_zero _
  let twoTriples : Set ((Fin n ⊕ Fin n) ⊕ Fin n → ℝ) :=
    ((fun q => q ∘ map1) ⁻¹' nearestPointRel M) ∩
    ((fun q => q ∘ map2) ⁻¹' nearestPointRel M) ∩
    neqSet
  have htwo_sa : TauCeti.IsSemialgebraic twoTriples :=
    ((hrel_sa.preimage_comp map1).inter (hrel_sa.preimage_comp map2)).inter hneq_sa
  let hasTwo : Set (Fin n → ℝ) :=
    (fun q : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ => q ∘ Sum.inr) '' twoTriples
  have hhasTwo_sa : TauCeti.IsSemialgebraic hasTwo := htwo_sa.image_comp_inr
  have heq : uniqueNearestLocus M = hasNearest ∩ hasTwoᶜ := by
    ext y
    simp only [uniqueNearestLocus, hasNearest, hasTwo, twoTriples, neqSet,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image,
      Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, huniq⟩
      refine ⟨⟨Sum.elim y x, hx, by ext i; rfl⟩, ?_⟩
      rintro ⟨q, ⟨⟨hq1, hq2⟩, ⟨i, hi⟩⟩, rfl⟩
      have hx1 : q ∘ (Sum.inl ∘ Sum.inl) = x := by
        apply huniq
        convert hq1 using 1
        ext (j | j) <;> rfl
      have hx2 : q ∘ (Sum.inl ∘ Sum.inr) = x := by
        apply huniq
        convert hq2 using 1
        ext (j | j) <;> rfl
      have hsame : q (Sum.inl (Sum.inl i)) = q (Sum.inl (Sum.inr i)) := by
        have h1 := congrFun hx1 i
        have h2 := congrFun hx2 i
        exact h1.trans h2.symm
      exact hi (by simp [hsame])
    · rintro ⟨⟨p, hp, rfl⟩, hno⟩
      refine ⟨p ∘ Sum.inr, by convert hp using 1; ext (i | i) <;> rfl, ?_⟩
      intro x' hx'
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i : Fin n, x' i ≠ (p ∘ Sum.inr) i := Function.ne_iff.mp hne
      let q : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ := Sum.elim (Sum.elim x' (p ∘ Sum.inr)) (p ∘ Sum.inl)
      refine hno ⟨q, ⟨⟨?_, ?_⟩, ⟨i, ?_⟩⟩, by ext j; rfl⟩
      · convert hx' using 1
        ext (j | j) <;> rfl
      · convert hp using 1
        ext (j | j) <;> rfl
      · simpa [q, sub_eq_zero] using hi
  rw [heq]
  exact hhas_sa.inter hhasTwo_sa.compl

/-- Any function `π : (Fin n → ℝ) → (Fin n → ℝ)` agreeing with the unique nearest point in `M` on
a `TauCeti.IsSemialgebraic` set `U ⊆ uniqueNearestLocus M` is `TauCeti.IsSemialgebraicOn π U`. -/
theorem isSemialgebraicOn_nearestPointProj {n : ℕ}
    {M U : Set (Fin n → ℝ)} {π : (Fin n → ℝ) → (Fin n → ℝ)}
    (hM : TauCeti.IsSemialgebraic M) (hU : TauCeti.IsSemialgebraic U)
    (hU_sub : U ⊆ uniqueNearestLocus M)
    (hπ : ∀ y ∈ U, Sum.elim y (π y) ∈ nearestPointRel M) :
    TauCeti.IsSemialgebraicOn π U := by
  have hrel_sa : TauCeti.IsSemialgebraic (nearestPointRel M) :=
    (isSemialgebraic_nearestPointRel hM).1
  rw [TauCeti.isSemialgebraicOn_def]
  refine ⟨hU, ?_⟩
  have hgraph : Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) ℝ ⁻¹' U.graphOn π =
      ((fun p : Fin n ⊕ Fin n → ℝ => p ∘ Sum.inl) ⁻¹' U) ∩ nearestPointRel M := by
    ext p
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hyU, hpi⟩
      refine ⟨hyU, ?_⟩
      have hmem := hπ (p ∘ Sum.inl) hyU
      rw [hpi] at hmem
      convert hmem using 1
      ext (i | i) <;> rfl
    · rintro ⟨hyU, hrel⟩
      refine ⟨hyU, ?_⟩
      obtain ⟨x₀, _, huniq⟩ := hU_sub hyU
      have h1 : π (p ∘ Sum.inl) = x₀ := huniq _ (hπ (p ∘ Sum.inl) hyU)
      have h2 : p ∘ Sum.inr = x₀ := huniq _ (by convert hrel using 1; ext (i | i) <;> rfl)
      exact h1.trans h2.symm
  rw [hgraph]
  exact (hU.preimage_comp Sum.inl).inter hrel_sa

/-- The open Euclidean `ε`-neighborhood `tubularEpsNbhd M ε` of a `TauCeti.IsSemialgebraic` set
`M ⊆ ℝ^n` is `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_tubularEpsNbhd {n : ℕ} {M : Set (Fin n → ℝ)}
    (hM : TauCeti.IsSemialgebraic M) (ε : ℝ) :
    TauCeti.IsSemialgebraic (tubularEpsNbhd M ε) := by
  let polyDist : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
    ∑ i : Fin n, (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i)) ^ 2
  let pairs : Set (Fin n ⊕ Fin n → ℝ) :=
    ((fun p : Fin n ⊕ Fin n → ℝ => p ∘ Sum.inl) ⁻¹' M) ∩
    {p | MvPolynomial.eval p polyDist < MvPolynomial.eval p (MvPolynomial.C (ε ^ 2))}
  have hpairs_sa : TauCeti.IsSemialgebraic pairs :=
    (hM.preimage_comp Sum.inl).inter (TauCeti.isSemialgebraic_eval_lt polyDist _)
  have heq : tubularEpsNbhd M ε = (fun p : Fin n ⊕ Fin n → ℝ => p ∘ Sum.inr) '' pairs := by
    ext y
    simp only [tubularEpsNbhd, pairs, polyDist, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxM, hlt⟩
      refine ⟨Sum.elim x y, ⟨by simpa [Function.comp] using hxM, ?_⟩, by ext i; rfl⟩
      simpa [sqDistCoord, Function.comp] using hlt
    · rintro ⟨p, ⟨hpM, hlt⟩, rfl⟩
      refine ⟨p ∘ Sum.inl, hpM, ?_⟩
      simpa [sqDistCoord, Function.comp] using hlt
  rw [heq]
  exact hpairs_sa.image_comp_inr

/-- First-variation orthogonality on a boundaryless `C²` submanifold of a real inner product space:
any global minimizer `x₀` of `x ↦ ‖f x - y‖` satisfies `y - f x₀ ∈ normalSubspace I f x₀`. -/
theorem sub_mem_normalSubspace_of_isMin_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 2 f) {y : V} {x₀ : M}
    (hmin : ∀ x : M, ‖y - f x₀‖ ≤ ‖y - f x‖) :
    y - f x₀ ∈ TauCeti.normalSubspace I f x₀ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let e := extChartAt I x₀
  let u₀ : E := e x₀
  let g : E → V := f ∘ e.symm
  have hx₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hgd : ContDiffOn ℝ 2 g e.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hdiff : DifferentiableAt ℝ g u₀ :=
    (hgd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (e.map_source hx₀))).differentiableAt
      (by norm_num)
  have hfd : HasFDerivAt g (fderiv ℝ g u₀) u₀ := hdiff.hasFDerivAt
  have hgu₀ : g u₀ = f x₀ := by simp [g, e, u₀]
  have hfd_sub : HasFDerivAt (fun u : E => g u - y) (fderiv ℝ g u₀) u₀ := hfd.sub_const y
  have hfd_sq : HasFDerivAt (fun u : E => ‖g u - y‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (g u₀ - y)).comp (fderiv ℝ g u₀)) u₀ := by
    have h := hfd_sub.inner ℝ hfd_sub
    have hfun : (fun u : E => ⟪g u - y, g u - y⟫_ℝ) = (fun u : E => ‖g u - y‖ ^ 2) := by
      funext u
      exact real_inner_self_eq_norm_sq (g u - y)
    rw [hfun] at h
    have hL : fderivInnerCLM ℝ (g u₀ - y, g u₀ - y) ∘L (fderiv ℝ g u₀).prod (fderiv ℝ g u₀) =
        (2 : ℝ) • (innerSL ℝ (g u₀ - y)).comp (fderiv ℝ g u₀) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, innerSL_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        real_inner_comm (fderiv ℝ g u₀ v) (g u₀ - y), two_mul]
    rwa [hL] at h
  have hloc : IsLocalMin (fun u : E => ‖g u - y‖ ^ 2) u₀ := by
    refine Filter.Eventually.mono (extChartAt_target_mem_nhds (I := I) x₀) fun u _ => ?_
    change ‖g u₀ - y‖ ^ 2 ≤ ‖g u - y‖ ^ 2
    rw [hgu₀, norm_sub_rev (f x₀) y, norm_sub_rev (g u) y]
    exact sq_le_sq' (by linarith [norm_nonneg (y - f x₀), norm_nonneg (y - g u)]) (hmin (e.symm u))
  have hzero := hloc.hasFDerivAt_eq_zero hfd_sq
  rw [TauCeti.normalSubspace_eq_of_mem_source hx₀ hdiff, Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) hzero
  have hv' : 2 * (⟪f x₀, fderiv ℝ g u₀ v⟫_ℝ - ⟪y, fderiv ℝ g u₀ v⟫_ℝ) = 0 := by
    simpa [hgu₀, inner_sub_left] using hv
  have hv0 : ⟪f x₀ - y, fderiv ℝ g u₀ v⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  rw [real_inner_comm]
  have hneg : y - f x₀ = -(f x₀ - y) := by abel
  rw [hneg, inner_neg_left]
  change -⟪f x₀ - y, fderiv ℝ g u₀ v⟫_ℝ = 0
  rw [hv0, neg_zero]

private lemma sqDistCoord_eq_norm_sq {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    sqDistCoord (WithLp.equiv 2 (Fin n → ℝ) y) (WithLp.equiv 2 (Fin n → ℝ) x) = ‖y - x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Lemma 4.2 (Part B — Tubular-Neighborhood Uniqueness & Semialgebraicity of Nearest-Point
Projection via `TauCeti`):**
Let `f : M → EuclideanSpace ℝ (Fin n)` be a compact boundaryless `C²` embedded submanifold.
1. Via `TauCeti.exists_isTubularNeighborhood_normalBundle`, there exists `ε > 0` such that the
   normal map `(x, v) ↦ f x + v` is an open embedding of `normalTube I f ε` onto the open
   `ε`-neighborhood `{y | ∃ x, ‖y - f x‖ < ε}`, furnishes `TauCeti.IsTubularNeighborhood` data,
   and every `y` in that tubular neighborhood has a **unique** nearest point `x₀ : M` on
   `range f`, realized by the normal-bundle projection (`(x₀, y - f x₀) ∈ normalTube I f ε`).
2. Whenever `M_coord = WithLp.equiv 2 (Fin n → ℝ) '' Set.range f ⊆ ℝ^n` is
   `TauCeti.IsSemialgebraic`, the coordinate tubular neighborhood `U = tubularEpsNbhd M_coord ε` is
   `TauCeti.IsSemialgebraic`, lies inside `uniqueNearestLocus M_coord`, and the canonical
   tubular-neighborhood nearest-point retraction `π : ℝ^n → ℝ^n` is `TauCeti.IsSemialgebraicOn π U`
   with quantifier-free-definable graph via `TauCeti.QuantifierElimination`. -/
theorem lemma_4_2_tubular_nearest_point_semialgebraic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [CompactSpace M] {n : ℕ}
    {f : M → EuclideanSpace ℝ (Fin n)}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    (hinj : Function.Injective f)
    (hM_sa : TauCeti.IsSemialgebraic (WithLp.equiv 2 (Fin n → ℝ) '' Set.range f)) :
    let M_coord : Set (Fin n → ℝ) := WithLp.equiv 2 (Fin n → ℝ) '' Set.range f
    ∃ ε > 0,
      Topology.IsOpenEmbedding
        ((TauCeti.normalTube I f ε).domRestrict
          fun p : M × EuclideanSpace ℝ (Fin n) => f p.1 + p.2) ∧
      TauCeti.IsTubularNeighborhood f
        {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
          (fun x : M => TauCeti.normalSubspace I f x) | ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ < ε}
        (fun p => f p.1.proj + p.1.2) ∧
      TauCeti.IsSemialgebraic (tubularEpsNbhd M_coord ε) ∧
      tubularEpsNbhd M_coord ε ⊆ uniqueNearestLocus M_coord ∧
      ∃ π : (Fin n → ℝ) → (Fin n → ℝ),
        TauCeti.IsSemialgebraicOn π (tubularEpsNbhd M_coord ε) ∧
        (∀ y ∈ tubularEpsNbhd M_coord ε,
          π y ∈ M_coord ∧
          Sum.elim y (π y) ∈ nearestPointRel M_coord ∧
          ∃ x₀ : M,
            WithLp.equiv 2 (Fin n → ℝ) (f x₀) = π y ∧
            (x₀, (WithLp.equiv 2 (Fin n → ℝ)).symm y - f x₀) ∈ TauCeti.normalTube I f ε) ∧
        (∀ x ∈ M_coord, π x = x) := by
  intro M_coord
  obtain ⟨ε₂, hε₂, htub⟩ := TauCeti.exists_isTubularNeighborhood_normalBundle hf himm hinj
  have huniq_all : ∀ y ∈ tubularEpsNbhd M_coord ε₂,
      ∃! x₀ : M,
        (∀ z : M, ‖(WithLp.equiv 2 (Fin n → ℝ)).symm y - f x₀‖ ≤
          ‖(WithLp.equiv 2 (Fin n → ℝ)).symm y - f z‖) := by
    rintro y ⟨w, ⟨_, ⟨x_w, rfl⟩, rfl⟩, hlt⟩
    let yE : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm y
    have hyE : WithLp.equiv 2 (Fin n → ℝ) yE = y := (WithLp.equiv 2 (Fin n → ℝ)).apply_symm_apply y
    have hdist_w : ‖yE - f x_w‖ < ε₂ := by
      have hsq : ‖yE - f x_w‖ ^ 2 < ε₂ ^ 2 := by
        rw [← sqDistCoord_eq_norm_sq, hyE]
        exact hlt
      nlinarith [norm_nonneg (yE - f x_w), hε₂]
    have hcont : Continuous (fun x : M => ‖yE - f x‖) := by
      have := hf.continuous
      fun_prop
    obtain ⟨x₀, -, hx₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨x_w, Set.mem_univ x_w⟩ hcont.continuousOn
    refine ⟨x₀, fun z => hx₀_min (Set.mem_univ z), ?_⟩
    intro x₁ hx₁_min
    have h0_lt : ‖yE - f x₀‖ < ε₂ := (hx₀_min (Set.mem_univ x_w)).trans_lt hdist_w
    have h1_lt : ‖yE - f x₁‖ < ε₂ := (hx₁_min x_w).trans_lt hdist_w
    have h0_norm : yE - f x₀ ∈ TauCeti.normalSubspace I f x₀ :=
      sub_mem_normalSubspace_of_isMin_norm hf (fun z => hx₀_min (Set.mem_univ z))
    have h1_norm : yE - f x₁ ∈ TauCeti.normalSubspace I f x₁ :=
      sub_mem_normalSubspace_of_isMin_norm hf hx₁_min
    let p₀ : {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
        (fun x : M => TauCeti.normalSubspace I f x) |
        ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ < ε₂} :=
      ⟨⟨x₀, ⟨yE - f x₀, h0_norm⟩⟩, h0_lt⟩
    let p₁ : {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
        (fun x : M => TauCeti.normalSubspace I f x) |
        ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ < ε₂} :=
      ⟨⟨x₁, ⟨yE - f x₁, h1_norm⟩⟩, h1_lt⟩
    have hmap_eq : f p₁.1.proj + p₁.1.2 = f p₀.1.proj + p₀.1.2 := by
      change f x₁ + (yE - f x₁) = f x₀ + (yE - f x₀)
      abel
    have hp_eq : p₁ = p₀ := htub.isOpenEmbedding.injective hmap_eq
    exact congrArg (fun p => p.1.proj) hp_eq
  have hsub : tubularEpsNbhd M_coord ε₂ ⊆ uniqueNearestLocus M_coord := by
    intro y hy
    obtain ⟨x₀, hx₀_min, hx₀_uniq⟩ := huniq_all y hy
    let yE : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm y
    have hyE : WithLp.equiv 2 (Fin n → ℝ) yE = y := (WithLp.equiv 2 (Fin n → ℝ)).apply_symm_apply y
    refine ⟨WithLp.equiv 2 (Fin n → ℝ) (f x₀), ?_, ?_⟩
    · refine ⟨⟨f x₀, ⟨x₀, rfl⟩, rfl⟩, ?_⟩
      rintro z ⟨_, ⟨x_z, rfl⟩, rfl⟩
      have hle : ‖yE - f x₀‖ ≤ ‖yE - f x_z‖ := hx₀_min x_z
      have hsq : ‖yE - f x₀‖ ^ 2 ≤ ‖yE - f x_z‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (yE - f x₀), norm_nonneg (yE - f x_z)]) hle
      change sqDistCoord y (WithLp.equiv 2 (Fin n → ℝ) (f x₀)) ≤
        sqDistCoord y (WithLp.equiv 2 (Fin n → ℝ) (f x_z))
      rw [← hyE, sqDistCoord_eq_norm_sq, sqDistCoord_eq_norm_sq]
      exact hsq
    · rintro w ⟨⟨_, ⟨x₁, rfl⟩, hx₁_w⟩, hw_min⟩
      have hx₁_w' : WithLp.equiv 2 (Fin n → ℝ) (f x₁) = w := hx₁_w
      have hx₁_min : ∀ z : M, ‖yE - f x₁‖ ≤ ‖yE - f z‖ := by
        intro z
        have hsq := hw_min (WithLp.equiv 2 (Fin n → ℝ) (f z)) ⟨f z, ⟨z, rfl⟩, rfl⟩
        have hsq' : ‖yE - f x₁‖ ^ 2 ≤ ‖yE - f z‖ ^ 2 := by
          rw [← sqDistCoord_eq_norm_sq, ← sqDistCoord_eq_norm_sq, hyE, hx₁_w']
          exact hsq
        nlinarith [norm_nonneg (yE - f x₁), norm_nonneg (yE - f z)]
      rw [← hx₁_w', hx₀_uniq x₁ hx₁_min]
  refine ⟨ε₂, hε₂, ?_, htub, isSemialgebraic_tubularEpsNbhd hM_sa ε₂, hsub, ?_⟩
  · let U := {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
      (fun x : M => TauCeti.normalSubspace I f x) | ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ < ε₂}
    let ι : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
        (fun x : M => TauCeti.normalSubspace I f x) → M × EuclideanSpace ℝ (Fin n) :=
      fun p => (p.proj, (p.2 : EuclideanSpace ℝ (Fin n)))
    have hι : Topology.IsEmbedding ι := TauCeti.isEmbedding_totalSpace_normalSubspace (I := I) f
    let σ : TauCeti.normalTube I f ε₂ ≃ₜ U :=
      { toFun := fun q =>
          let hq := TauCeti.mem_normalTube.mp q.2
          ⟨⟨q.1.1, ⟨q.1.2, hq.1⟩⟩, hq.2⟩
        invFun := fun p => ⟨ι p.1, TauCeti.mem_normalTube.mpr ⟨p.1.2.2, p.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (hι.isInducing.continuous_iff.mpr continuous_subtype_val).subtype_mk _
        continuous_invFun := (hι.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hcomp : ((TauCeti.normalTube I f ε₂).domRestrict
        fun p : M × EuclideanSpace ℝ (Fin n) => f p.1 + p.2) =
        (fun p : U => f p.1.proj + p.1.2) ∘ σ := rfl
    rw [hcomp]
    exact htub.isOpenEmbedding.comp σ.isOpenEmbedding
  · classical
    let π : (Fin n → ℝ) → (Fin n → ℝ) := fun y =>
      if h : y ∈ uniqueNearestLocus M_coord then Classical.choose h else y
    have hπ_rel : ∀ y ∈ tubularEpsNbhd M_coord ε₂, Sum.elim y (π y) ∈ nearestPointRel M_coord := by
      intro y hy
      have hyU : y ∈ uniqueNearestLocus M_coord := hsub hy
      have hch : π y = Classical.choose hyU := by
        dsimp only [π]
        split_ifs
        rfl
      rw [hch]
      exact (Classical.choose_spec hyU).1
    refine ⟨π,
      isSemialgebraicOn_nearestPointProj hM_sa (isSemialgebraic_tubularEpsNbhd hM_sa ε₂) hsub hπ_rel,
      ?_, ?_⟩
    · intro y hy
      have hrel := hπ_rel y hy
      have hmem : π y ∈ M_coord := by simpa [nearestPointRel, Function.comp] using hrel.1
      obtain ⟨_, ⟨x₀, rfl⟩, hx₀_eq⟩ := hmem
      let yE : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm y
      have hyE : WithLp.equiv 2 (Fin n → ℝ) yE = y := (WithLp.equiv 2 (Fin n → ℝ)).apply_symm_apply y
      have hx₀_min : ∀ z : M, ‖yE - f x₀‖ ≤ ‖yE - f z‖ := by
        intro z
        have hsq := hrel.2 (WithLp.equiv 2 (Fin n → ℝ) (f z)) ⟨f z, ⟨z, rfl⟩, rfl⟩
        have hsq' : ‖yE - f x₀‖ ^ 2 ≤ ‖yE - f z‖ ^ 2 := by
          rw [← sqDistCoord_eq_norm_sq, ← sqDistCoord_eq_norm_sq, hyE, hx₀_eq]
          exact hsq
        nlinarith [norm_nonneg (yE - f x₀), norm_nonneg (yE - f z)]
      obtain ⟨w, hwM, hlt⟩ := hy
      obtain ⟨_, ⟨x_w, rfl⟩, rfl⟩ := hwM
      have hdist_w : ‖yE - f x_w‖ < ε₂ := by
        have hsq : ‖yE - f x_w‖ ^ 2 < ε₂ ^ 2 := by
          rw [← sqDistCoord_eq_norm_sq, hyE]
          exact hlt
        nlinarith [norm_nonneg (yE - f x_w), hε₂]
      refine ⟨⟨f x₀, ⟨x₀, rfl⟩, hx₀_eq⟩, hrel, x₀, hx₀_eq, ?_⟩
      exact TauCeti.mem_normalTube.mpr
        ⟨sub_mem_normalSubspace_of_isMin_norm hf hx₀_min, (hx₀_min x_w).trans_lt hdist_w⟩
    · intro x hx
      have hx_nbhd : x ∈ tubularEpsNbhd M_coord ε₂ := by
        refine ⟨x, hx, ?_⟩
        have h0 : sqDistCoord x x = 0 := by simp [sqDistCoord]
        rw [h0]
        positivity
      have hxU : x ∈ uniqueNearestLocus M_coord := hsub hx_nbhd
      have hself : Sum.elim x x ∈ nearestPointRel M_coord := by
        refine ⟨by simpa [Function.comp] using hx, fun z _ => ?_⟩
        have h0 : sqDistCoord x x = 0 := by simp [sqDistCoord]
        have hnn : 0 ≤ sqDistCoord x z := Finset.sum_nonneg fun i _ => sq_nonneg _
        simpa [Function.comp, h0] using hnn
      have hπ_eq := (Classical.choose_spec hxU).2 x hself
      have hchoose : π x = Classical.choose hxU := by
        dsimp only [π]
        split_ifs
        rfl
      rw [hchoose, ← hπ_eq]

end NonPeriodsDeep

end
