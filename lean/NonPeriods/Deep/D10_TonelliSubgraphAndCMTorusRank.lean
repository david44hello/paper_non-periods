-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.D02_CMNonvanishingAndViuSosCube
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tonelli Fiber-Length Projection, Fubini/Subgraph/Disjoint Assembly, and CM Torus Rank

Proves unconditionally in pure Mathlib:
1. `tonelli_fiber_length_projection`: For a measurable set `S ⊆ ℝ^m × ℝ` of finite
   volume, the fiber length `L x = volume {y | (x, y) ∈ S}` is a.e. finite, the
   truncated real fiber-length function `f x = if L x = ⊤ then 0 else (L x).toReal`
   is nonnegative and integrable, and `∫ x, f x = (volume S).toReal`.
2. Measure-theoretic assembly primitives for effective volume realization:
   - `fubini_product_integral`: `(∫ x in Ω₁, f x) * (∫ y in Ω₂, g y) = ∫ p in Ω₁ ×ˢ Ω₂, f p.1 * g p.2`.
   - `unit_interval_padding_integral`: padding `Ω ⊆ ℝ^d` by `[0, 1]^k` preserves the integral.
   - `subgraph_volume_eq_ofReal_integral`: for bounded measurable `Ω ⊆ ℝ^D` and bounded
     nonnegative measurable `f` on `Ω`, the subgraph `{p | p.1 ∈ Ω ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1}`
     is bounded, measurable, and has volume `ENNReal.ofReal (∫ x in Ω, f x)`.
   - `disjoint_rational_translation_assembly`: finitely many bounded measurable sets in `ℝ^D`
     (`1 ≤ D`) have rational translations whose images are pairwise disjoint with bounded
     measurable union of volume equal to the sum of their volumes.
3. `cm_hodge_cocharacter_span_eq_top` and `cm_hodge_cocharacter_finrank`:
   Given `L` pairwise distinct nontrivial quadratic characters `η : Fin L → (G →* ℚˣ)`,
   the cocharacter vectors `v g = Fin.cons 1 (fun i => (1 + (η i g : ℚ)) / 2)` span
   all of `Fin (L + 1) → ℚ` (hence have `ℚ`-rank `1 + L`), proved unconditionally via
   Dedekind's linear independence of characters (`linearIndependent_monoidHom`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped BigOperators ENNReal

namespace NonPeriods

/-! ## 1. Tonelli Fiber-Length Projection -/

/-- Fiber length `L(x) = volume {y ∈ ℝ | (x, y) ∈ S}` of a set `S ⊆ ℝ^m × ℝ`. -/
noncomputable def fiberLength {m : ℕ} (S : Set ((Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) : ℝ≥0∞ :=
  volume {y : ℝ | (x, y) ∈ S}

/-- Real-valued fiber length `f(x) = if L(x) = ⊤ then 0 else L(x).toReal`. -/
noncomputable def fiberLengthReal {m : ℕ} (S : Set ((Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) : ℝ :=
  if fiberLength S x = ⊤ then 0 else (fiberLength S x).toReal

private lemma fiberLengthReal_eq_toReal {m : ℕ} (S : Set ((Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) :
    fiberLengthReal S x = (fiberLength S x).toReal := by
  unfold fiberLengthReal
  split_ifs with h
  · simp [h]
  · rfl

/-- Tonelli fiber-length projection: for any measurable set `S ⊆ ℝ^m × ℝ` with `volume S < ⊤`,
the fiber lengths `L x = volume {y | (x, y) ∈ S}` are a.e. finite, `f x = (L x).toReal`
is nonnegative and integrable, and `∫ x, f x = (volume S).toReal`. -/
theorem tonelli_fiber_length_projection {m : ℕ} {S : Set ((Fin m → ℝ) × ℝ)}
    (hS : MeasurableSet S) (hS_fin : volume S < ⊤) :
    (∀ᵐ x : Fin m → ℝ, fiberLength S x < ⊤) ∧
      (∀ x : Fin m → ℝ, 0 ≤ fiberLengthReal S x) ∧
      Integrable (fiberLengthReal S) volume ∧
      (∫ x : Fin m → ℝ, fiberLengthReal S x) = (volume S).toReal := by
  have hmeas : Measurable (fiberLength S) :=
    measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS
  have hlint : (∫⁻ x : Fin m → ℝ, fiberLength S x) = volume S := by
    have hprod := MeasureTheory.Measure.prod_apply (μ := (volume : Measure (Fin m → ℝ)))
      (ν := (volume : Measure ℝ)) hS
    simpa [fiberLength, Measure.volume_eq_prod, Set.preimage] using hprod.symm
  have hlint_ne_top : (∫⁻ x : Fin m → ℝ, fiberLength S x) ≠ ⊤ := by
    rw [hlint]
    exact hS_fin.ne
  have hae : ∀ᵐ x : Fin m → ℝ, fiberLength S x < ⊤ :=
    MeasureTheory.ae_lt_top hmeas hlint_ne_top
  have hnonneg : ∀ x : Fin m → ℝ, 0 ≤ fiberLengthReal S x := by
    intro x
    rw [fiberLengthReal_eq_toReal]
    exact ENNReal.toReal_nonneg
  have hfun : fiberLengthReal S = fun x => (fiberLength S x).toReal :=
    funext (fiberLengthReal_eq_toReal S)
  have hint : Integrable (fiberLengthReal S) volume := by
    rw [hfun]
    exact MeasureTheory.integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlint_ne_top
  have heq : (∫ x : Fin m → ℝ, fiberLengthReal S x) = (volume S).toReal := by
    rw [hfun]
    have h2 := MeasureTheory.integral_toReal hmeas.aemeasurable hae
    rw [hlint] at h2
    exact h2
  exact ⟨hae, hnonneg, hint, heq⟩

/-! ## 2. Fubini Product, Unit-Interval Padding, Subgraph Volume, & Disjoint Assembly -/

/-- Fubini product formula on measurable sets `Ω₁ ⊆ ℝ^{d₁}` and `Ω₂ ⊆ ℝ^{d₂}`:
`(∫ x in Ω₁, f x) * (∫ y in Ω₂, g y) = ∫ p in Ω₁ ×ˢ Ω₂, f p.1 * g p.2`. -/
theorem fubini_product_integral {d₁ d₂ : ℕ}
    {Ω₁ : Set (Fin d₁ → ℝ)} {Ω₂ : Set (Fin d₂ → ℝ)}
    (f : (Fin d₁ → ℝ) → ℝ) (g : (Fin d₂ → ℝ) → ℝ) :
    (∫ x in Ω₁, f x) * (∫ y in Ω₂, g y) =
      ∫ p in Ω₁ ×ˢ Ω₂, f p.1 * g p.2 := by
  have hprod :
      (volume : Measure ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))).restrict (Ω₁ ×ˢ Ω₂) =
        ((volume : Measure (Fin d₁ → ℝ)).restrict Ω₁).prod
          ((volume : Measure (Fin d₂ → ℝ)).restrict Ω₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod, MeasureTheory.integral_prod_mul]

/-- The `k`-dimensional unit cube `[0, 1]^k ⊆ ℝ^k`. -/
def unitCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

private lemma volume_unitCube (k : ℕ) : volume (unitCube k) = 1 := by
  simp only [unitCube, MeasureTheory.volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one]

/-- Padding a region `Ω ⊆ ℝ^d` by `[0, 1]^k` preserves the integral of `f`
(independent of the dummy coordinates). -/
theorem unit_interval_padding_integral {d k : ℕ}
    (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    (∫ p in Ω ×ˢ unitCube k, f p.1) = ∫ x in Ω, f x := by
  have h := fubini_product_integral (Ω₁ := Ω) (Ω₂ := unitCube k) f (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]
  have hcube : (∫ _y in unitCube k, (1 : ℝ)) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube]
    simp
  rw [hcube, mul_one]

/-- Subgraph `{ (x, y) ∈ ℝ^D × ℝ : x ∈ Ω ∧ 0 ≤ y ≤ f x }` of a function `f` over `Ω`. -/
def subgraphSet {D : ℕ} (Ω : Set (Fin D → ℝ)) (f : (Fin D → ℝ) → ℝ) :
    Set ((Fin D → ℝ) × ℝ) :=
  {p | p.1 ∈ Ω ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1}

/-- Subgraph volume identity: for bounded measurable `Ω ⊆ ℝ^D` and a measurable function `f`
satisfying `0 ≤ f x ≤ M` on `Ω`, the subgraph `subgraphSet Ω f` is bounded, measurable,
and has exact `(D + 1)`-dimensional Lebesgue volume `ENNReal.ofReal (∫ x in Ω, f x)`. -/
theorem subgraph_volume_eq_ofReal_integral {D : ℕ}
    {Ω : Set (Fin D → ℝ)} {f : (Fin D → ℝ) → ℝ} {M : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hf_le : ∀ x ∈ Ω, f x ≤ M) :
    let G := subgraphSet Ω f
    MeasurableSet G ∧ Bornology.IsBounded G ∧
      volume G = ENNReal.ofReal (∫ x in Ω, f x) := by
  intro G
  have hG_meas : MeasurableSet G := by
    have hEq : G = (Prod.fst ⁻¹' Ω) ∩ ({p : (Fin D → ℝ) × ℝ | 0 ≤ p.2} ∩
        {p : (Fin D → ℝ) × ℝ | p.2 ≤ f p.1}) := by
      ext p; simp [G, subgraphSet]
    rw [hEq]
    exact (hΩ_meas.preimage measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hf_meas.comp measurable_fst)))
  have hG_bdd : Bornology.IsBounded G := by
    have hsub : G ⊆ Ω ×ˢ Set.Icc (0 : ℝ) M := by
      rintro ⟨x, y⟩ ⟨hx, hy0, hyf⟩
      exact ⟨hx, hy0, hyf.trans (hf_le x hx)⟩
    exact (hΩ_bdd.prod (isBounded_Icc (0 : ℝ) M)).subset hsub
  have hvol_Ω_lt : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have hIntegrable : IntegrableOn f Ω volume := by
    refine IntegrableOn.of_bound hvol_Ω_lt hf_meas.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x hx)]
    exact (hf_le x hx).trans (le_max_left M 0)
  have hf_ae_nonneg : 0 ≤ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    exact hf_nonneg x hx
  have hfiber : ∀ x : Fin D → ℝ,
      volume (Prod.mk x ⁻¹' G) = Ω.indicator (fun x => ENNReal.ofReal (f x)) x := by
    intro x
    by_cases hx : x ∈ Ω
    · have hpre : Prod.mk x ⁻¹' G = Set.Icc (0 : ℝ) (f x) := by
        ext y; simp [G, subgraphSet, hx]
      rw [hpre, Real.volume_Icc, sub_zero, Set.indicator_of_mem hx]
    · have hpre : Prod.mk x ⁻¹' G = ∅ := by
        ext y; simp [G, subgraphSet, hx]
      rw [hpre, measure_empty, Set.indicator_of_notMem hx]
  have hvol_G : volume G = ENNReal.ofReal (∫ x in Ω, f x) := by
    calc
      volume G = ∫⁻ x : Fin D → ℝ, volume (Prod.mk x ⁻¹' G) := by
        rw [Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hG_meas]
      _ = ∫⁻ x : Fin D → ℝ, Ω.indicator (fun x => ENNReal.ofReal (f x)) x := by
        simp_rw [hfiber]
      _ = ∫⁻ x in Ω, ENNReal.ofReal (f x) := by
        rw [MeasureTheory.lintegral_indicator hΩ_meas]
      _ = ENNReal.ofReal (∫ x in Ω, f x) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntegrable hf_ae_nonneg).symm
  exact ⟨hG_meas, hG_bdd, hvol_G⟩

private lemma measurableSet_ratTranslate_image' {D : ℕ} (v : Fin D → ℚ) {E : Set (Fin D → ℝ)}
    (hE : MeasurableSet E) :
    MeasurableSet (ratTranslate v '' E) := by
  have heq : ratTranslate v = fun x : Fin D → ℝ => x + fun i => (v i : ℝ) := by
    ext x i; rfl
  rw [heq]
  exact (MeasurableEquiv.addRight (fun i => (v i : ℝ))).measurableSet_image.mpr hE

private lemma volume_ratTranslate_image' {D : ℕ} (v : Fin D → ℚ) (E : Set (Fin D → ℝ)) :
    volume (ratTranslate v '' E) = volume E := by
  let w : Fin D → ℝ := fun i => (v i : ℝ)
  have himg : ratTranslate v '' E = (fun x : Fin D → ℝ => x + (-w)) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have htr : ratTranslate v x + (-w) = x := by
        ext i; simp [ratTranslate, w]
      rw [htr]
      exact hx
    · intro hy
      refine ⟨y + (-w), hy, ?_⟩
      ext i; simp [ratTranslate, w]
  rw [himg]
  exact MeasureTheory.measure_preimage_add_right volume (-w) E

private lemma isBounded_ratTranslate_image {D : ℕ} (v : Fin D → ℚ) {E : Set (Fin D → ℝ)}
    (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (ratTranslate v '' E) := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : Fin D → ℝ)
  let w : Fin D → ℝ := fun i => (v i : ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin D → ℝ)]
  refine ⟨R + ‖w‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have heq : ratTranslate v x = x + w := by ext i; rfl
  rw [Metric.mem_closedBall, dist_zero_right, heq]
  linarith [norm_add_le x w, hnorm]

/-- Disjoint rational-translation assembly in `ℝ^D` (`1 ≤ D`):
given finitely many bounded measurable sets `E : Fin n → Set (Fin D → ℝ)`, there exist
rational translation vectors `v : Fin n → (Fin D → ℚ)` such that the translated sets
`ratTranslate (v i) '' (E i)` are pairwise disjoint, their union is bounded and measurable,
and `volume (⋃ i, ratTranslate (v i) '' (E i)) = ∑ i, volume (E i)`. -/
theorem disjoint_rational_translation_assembly {D n : ℕ} (hD : 0 < D)
    (E : Fin n → Set (Fin D → ℝ))
    (hE_meas : ∀ i : Fin n, MeasurableSet (E i))
    (hE_bdd : ∀ i : Fin n, Bornology.IsBounded (E i)) :
    ∃ v : Fin n → (Fin D → ℚ),
      Pairwise (fun i j => Disjoint (ratTranslate (v i) '' (E i)) (ratTranslate (v j) '' (E j))) ∧
      MeasurableSet (⋃ i : Fin n, ratTranslate (v i) '' (E i)) ∧
      Bornology.IsBounded (⋃ i : Fin n, ratTranslate (v i) '' (E i)) ∧
      volume (⋃ i : Fin n, ratTranslate (v i) '' (E i)) = ∑ i : Fin n, volume (E i) := by
  have hunion_bdd : Bornology.IsBounded (⋃ i : Fin n, E i) :=
    Bornology.isBounded_iUnion.mpr hE_bdd
  obtain ⟨R₀, hR₀⟩ := hunion_bdd.subset_closedBall (0 : Fin D → ℝ)
  set R : ℕ := Nat.ceil (max R₀ 0) + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_ge : ∀ (i : Fin n) (x : Fin D → ℝ), x ∈ E i → ‖x‖ ≤ (R : ℝ) := by
    intro i x hx
    have hmem : x ∈ Metric.closedBall (0 : Fin D → ℝ) R₀ := hR₀ (Set.mem_iUnion.mpr ⟨i, hx⟩)
    have h1 : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have h2 : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    have h3 : max R₀ 0 ≤ (Nat.ceil (max R₀ 0) : ℝ) := Nat.le_ceil _
    have h4 : (Nat.ceil (max R₀ 0) : ℝ) ≤ (R : ℝ) := by
      simp only [R]; push_cast; linarith
    exact h1.trans (h2.trans (h3.trans h4))
  let idx0 : Fin D := ⟨0, hD⟩
  let v : Fin n → (Fin D → ℚ) := fun i j =>
    if j = idx0 then ((3 * R * i.1 : ℕ) : ℚ) else 0
  have hdisj : Pairwise (fun i j =>
      Disjoint (ratTranslate (v i) '' (E i)) (ratTranslate (v j) '' (E j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
    have h0_eq : ratTranslate (v i) x₁ idx0 = ratTranslate (v j) x₂ idx0 :=
      congrFun (hy₁.trans hy₂.symm) idx0
    have hvi : (v i idx0 : ℝ) = (3 * (R : ℝ) * (i.1 : ℝ)) := by
      simp [v]
    have hvj : (v j idx0 : ℝ) = (3 * (R : ℝ) * (j.1 : ℝ)) := by
      simp [v]
    have hx₁_abs : |x₁ idx0| ≤ (R : ℝ) := by
      have := norm_le_pi_norm x₁ idx0
      rw [Real.norm_eq_abs] at this
      exact this.trans (hR_ge i x₁ hx₁)
    have hx₂_abs : |x₂ idx0| ≤ (R : ℝ) := by
      have := norm_le_pi_norm x₂ idx0
      rw [Real.norm_eq_abs] at this
      exact this.trans (hR_ge j x₂ hx₂)
    have hcoord : x₁ idx0 + 3 * (R : ℝ) * (i.1 : ℝ) = x₂ idx0 + 3 * (R : ℝ) * (j.1 : ℝ) := by
      simpa [ratTranslate, hvi, hvj] using h0_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hx₁_le : x₁ idx0 ≤ (R : ℝ) := (abs_le.mp hx₁_abs).2
      have hx₂_ge : -(R : ℝ) ≤ x₂ idx0 := (abs_le.mp hx₂_abs).1
      nlinarith
    · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hx₂_le : x₂ idx0 ≤ (R : ℝ) := (abs_le.mp hx₂_abs).2
      have hx₁_ge : -(R : ℝ) ≤ x₁ idx0 := (abs_le.mp hx₁_abs).1
      nlinarith
  have hmeas : MeasurableSet (⋃ i : Fin n, ratTranslate (v i) '' (E i)) :=
    MeasurableSet.iUnion fun i => measurableSet_ratTranslate_image' (v i) (hE_meas i)
  have hbdd : Bornology.IsBounded (⋃ i : Fin n, ratTranslate (v i) '' (E i)) :=
    Bornology.isBounded_iUnion.mpr fun i => isBounded_ratTranslate_image (v i) (hE_bdd i)
  have hvol : volume (⋃ i : Fin n, ratTranslate (v i) '' (E i)) = ∑ i : Fin n, volume (E i) := by
    rw [MeasureTheory.measure_iUnion hdisj
      (fun i => measurableSet_ratTranslate_image' (v i) (hE_meas i)), tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => volume_ratTranslate_image' (v i) (E i)
  exact ⟨v, hdisj, hmeas, hbdd, hvol⟩

/-! ## 3. CM Hodge-Cocharacter Torus Rank `= 1 + L` via Dedekind Character Independence -/

/-- Cocharacter vector `v(g) = (1, (1 + η₁(g))/2, …, (1 + η_L(g))/2) ∈ ℚ^{L + 1}`
associated to a family of characters `η : Fin L → (G →* ℚˣ)`. -/
def cmCocharacterVec {G : Type*} [Group G] {L : ℕ}
    (η : Fin L → (G →* ℚˣ)) (g : G) : Fin (L + 1) → ℚ :=
  Fin.cons (1 : ℚ) (fun i => (1 + ((η i g : ℚˣ) : ℚ)) / 2)

/-- For any group `G` and any `L` pairwise distinct nontrivial characters
`η : Fin L → (G →* ℚˣ)` (without assuming linear disjointness or quadraticity),
the cocharacter vectors `cmCocharacterVec η g` span all of `Fin (L + 1) → ℚ`. -/
theorem cm_hodge_cocharacter_span_eq_top_general {G : Type*} [Group G] {L : ℕ}
    (η : Fin L → (G →* ℚˣ))
    (h_nontriv : ∀ i : Fin L, η i ≠ 1)
    (h_inj : Function.Injective η) :
    Submodule.span ℚ (Set.range (cmCocharacterVec η)) = ⊤ := by
  set S : Submodule ℚ (Fin (L + 1) → ℚ) := Submodule.span ℚ (Set.range (cmCocharacterVec η))
  -- Any linear functional vanishing on `Set.range (cmCocharacterVec η)` must vanish identically
  have hlin_zero : ∀ φ : Module.Dual ℚ (Fin (L + 1) → ℚ),
      (∀ g : G, φ (cmCocharacterVec η g) = 0) → φ = 0 := by
    intro φ hφ
    let c : Fin (L + 1) → ℚ := fun k => φ (Pi.single k (1 : ℚ))
    have hφ_eval : ∀ w : Fin (L + 1) → ℚ, φ w = ∑ k : Fin (L + 1), c k * w k := by
      intro w
      have hw : w = ∑ k : Fin (L + 1), w k • Pi.single k (1 : ℚ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, c, mul_comm]
    -- Build the `L + 1` pairwise distinct monoid homomorphisms `G →* ℚ`
    let χ : Fin (L + 1) → (G →* ℚ) :=
      Fin.cons (1 : G →* ℚ) (fun i => (Units.coeHom ℚ).comp (η i))
    have hχ_inj : Function.Injective χ := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases (fun _ => rfl) (fun j h0j => ?_) b
        exfalso
        apply h_nontriv j
        ext g
        have hg := congrFun (congrArg DFunLike.coe h0j) g
        simpa [χ] using hg.symm
      · refine Fin.cases (fun hi0 => ?_) (fun j hij => ?_) b
        · exfalso
          apply h_nontriv i
          ext g
          have hg := congrFun (congrArg DFunLike.coe hi0) g
          simpa [χ] using hg
        · congr 1
          apply h_inj
          ext g
          have hg := congrFun (congrArg DFunLike.coe hij) g
          simpa [χ] using hg
    have hLI : LinearIndependent ℚ (fun k : Fin (L + 1) => (χ k : G → ℚ)) :=
      (linearIndependent_monoidHom G ℚ).comp χ hχ_inj
    let a : Fin (L + 1) → ℚ :=
      Fin.cons (c 0 + (1 / 2 : ℚ) * ∑ i : Fin L, c i.succ) (fun i => (1 / 2 : ℚ) * c i.succ)
    have hsum_zero : ∑ k : Fin (L + 1), a k • (χ k : G → ℚ) = 0 := by
      funext g
      have h0 : ∑ k : Fin (L + 1), c k * cmCocharacterVec η g k = 0 := by
        rw [← hφ_eval (cmCocharacterVec η g)]
        exact hφ g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Fin.sum_univ_succ] at h0 ⊢
      simp only [a, χ, cmCocharacterVec, Fin.cons_zero, Fin.cons_succ, MonoidHom.one_apply,
        MonoidHom.comp_apply, Units.coeHom_apply, mul_one] at h0 ⊢
      have hrewrite :
          ∑ i : Fin L, c i.succ * ((1 + ((η i g : ℚˣ) : ℚ)) / 2) =
            (1 / 2 : ℚ) * (∑ i : Fin L, c i.succ) +
              ∑ i : Fin L, ((1 / 2 : ℚ) * c i.succ) * ((η i g : ℚˣ) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      linarith [h0, hrewrite]
    have ha_zero : ∀ k : Fin (L + 1), a k = 0 :=
      Fintype.linearIndependent_iff.mp hLI a hsum_zero
    have hc_succ : ∀ i : Fin L, c i.succ = 0 := by
      intro i
      have hi := ha_zero i.succ
      simp only [a, Fin.cons_succ] at hi
      linarith
    have hc_zero : c 0 = 0 := by
      have h0 := ha_zero 0
      simp only [a, Fin.cons_zero, hc_succ, Finset.sum_const_zero, mul_zero, add_zero] at h0
      exact h0
    have hc_all : ∀ k : Fin (L + 1), c k = 0 := Fin.cases hc_zero hc_succ
    apply LinearMap.ext
    intro w
    rw [hφ_eval w]
    simp [hc_all]
  -- Deduce `S = ⊤` via `Submodule.exists_isCompl` and coordinate projection on `Fin (L + 1) → ℚ`
  by_contra hne
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
  have hT_ne : T ≠ ⊥ := by
    intro hT
    have htop : S ⊔ T = ⊤ := hcompl.sup_eq_top
    rw [hT, sup_bot_eq] at htop
    exact hne htop
  obtain ⟨w, hwT, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  obtain ⟨j, hj⟩ : ∃ j : Fin (L + 1), w j ≠ 0 := Function.ne_iff.mp hw_ne
  let ψ : Module.Dual ℚ (Fin (L + 1) → ℚ) := LinearMap.proj j
  -- Project onto `T` along `S ⊕ T = ⊤` and compose with `ψ`
  let projT : (Fin (L + 1) → ℚ) →ₗ[ℚ] (Fin (L + 1) → ℚ) :=
    T.subtype.comp (Submodule.projectionOnto T S hcompl.symm)
  let φ : Module.Dual ℚ (Fin (L + 1) → ℚ) := ψ.comp projT
  have hφ_vanish : ∀ g : G, φ (cmCocharacterVec η g) = 0 := by
    intro g
    have hmem : cmCocharacterVec η g ∈ S := Submodule.subset_span ⟨g, rfl⟩
    have hproj : projT (cmCocharacterVec η g) = 0 := by
      change ((Submodule.projectionOnto T S hcompl.symm (cmCocharacterVec η g) : T) : Fin (L + 1) → ℚ) = 0
      rw [Submodule.projectionOnto_apply_right hcompl.symm ⟨cmCocharacterVec η g, hmem⟩]
      rfl
    simp [φ, hproj]
  have hφ_zero : φ = 0 := hlin_zero φ hφ_vanish
  have hφ_w : φ w = w j := by
    have hproj : projT w = w := by
      change ((Submodule.projectionOnto T S hcompl.symm w : T) : Fin (L + 1) → ℚ) = w
      rw [Submodule.projectionOnto_apply_left hcompl.symm ⟨w, hwT⟩]
    simp [φ, ψ, hproj]
  have : w j = 0 := by rw [← hφ_w, hφ_zero]; rfl
  exact hj this

/-- Proposition 6.3 CM Hodge-cocharacter torus rank:
for `L` pairwise distinct nontrivial quadratic characters `η : Fin L → (G →* ℚˣ)`,
the cocharacter vectors `cmCocharacterVec η g` span all of `Fin (L + 1) → ℚ`
and have `ℚ`-rank `1 + L`. -/
theorem cm_hodge_cocharacter_torus_rank {G : Type*} [Group G] {L : ℕ}
    (η : Fin L → (G →* ℚˣ))
    (h_nontriv : ∀ i : Fin L, η i ≠ 1)
    (h_inj : Function.Injective η)
    (_h_quad : ∀ (i : Fin L) (g : G), (η i g) ^ 2 = 1) :
    Submodule.span ℚ (Set.range (cmCocharacterVec η)) = ⊤ ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (cmCocharacterVec η))) = 1 + L := by
  have hspan := cm_hodge_cocharacter_span_eq_top_general η h_nontriv h_inj
  refine ⟨hspan, ?_⟩
  rw [hspan, finrank_top, Module.finrank_fin_fun]
  omega

end NonPeriods

end
