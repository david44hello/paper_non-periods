-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Hodge.Mixed.Basic
public import TauCeti.Geometry.Hodge.Mixed.Abelian
public import TauCeti.Geometry.Hodge.Mixed.DeligneSplitting
public import TauCeti.Geometry.Hodge.Mixed.Strictness
public import TauCeti.Geometry.Hodge.Mixed.Graded
public import TauCeti.Geometry.Hodge.Mixed.Substructure
public import TauCeti.Geometry.Hodge.Mixed.Subobject
public import TauCeti.Geometry.Hodge.Mixed.Quotient
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.Tate.Twist
public import TauCeti.Geometry.Hodge.TensorProduct.Basic
public import TauCeti.Geometry.Hodge.InducedPolarization
public import TauCeti.Geometry.Hodge.HodgeForm
public import TauCeti.Geometry.Hodge.Metric
public import TauCeti.Geometry.Hodge.Retract
public import TauCeti.Geometry.Hodge.Semisimple

/-!
# Mixed Hodge Strictness, Boundary-Weight Induction, and Polarization Splitting via `TauCeti`

Formalizes the Mixed Hodge and polarized pure Hodge foundations for the paper
(*Non-periods*) directly on `TauCeti.Hodge.MixedHodgeStructure` and polarized
`TauCeti.Hodge.HodgeStructure`:

1. **Proposition 2.2 (Mixed Hodge strictness & Hodge-number intervals):**
   - Linear equivalence `deligneSplittingEquivGradedPiece` identifying Deligne's bigrading
     piece `I^{p,q}` with the pure Hodge component `H^{p,q}` of `Gr^W_{p+q}`.
   - Exactness of the weight steps `W_k`, Hodge steps `F^p`, Deligne pieces `I^{p,q}`,
     rational and complex weight-graded pieces `Gr^W_k`, and Hodge-graded pieces `Gr_F^p`
     on exact sequences of `MixedHodgeStructure`s, proved directly from `Mixed.Strictness`.
   - Tate twists `tateTwistMHS` of `MixedHodgeStructure`s with exact bigrading shift
     `I^{p,q}(M(m)) = I^{p+m, q+m}(M)`.
   - Preservation and transfer of Hodge-number intervals `[lo, hi]` from contributing
     graded pieces across subobjects, quotients, extensions (via strictness), Tate twists
     (giving `[q, min(a - r, n - r)] ⊆ [0, min(a, n)]` from Proposition 2.2's spectral
     sequence inputs), and pure Hodge tensor products.
2. **Theorem 6.5 (Boundary-weight strictness induction):**
   - Lifting weight-`k` rational classes (in particular weight `-i` homology classes) across
     localization sequences `M_c → M → M_o` of `MixedHodgeStructure`s via `Mixed.Strictness`.
   - Single-step and multi-stratum finite-filtration induction proving that generating sets
     on open boundary strata lift and generate the entire weight-`k` subspace `W_k M` (and
     graded piece `Gr^W_k M`), together with the torus weight-parity criterion
     `2(2e - i) - 2e = -i ↔ i = 2e`.
3. **Theorem 6.5 (Hodge–Riemann polarization direct-sum splitting):**
   - Identification of the Hermitian Hodge-metric orthogonal complement (`HodgeForm`, `Metric`)
     with the rational polarizing-form orthogonal complement (`Orthogonal`) for any rational
     sub-Hodge-structure `K ≤ H`.
   - Canonical splitting `IsCompl K K^⊥` in the lattice of rational Hodge substructures, over
     `ℚ` and `ℂ`, with induced polarizations on both summands (`InducedPolarization`) and an
     explicit categorical binary-biproduct splitting `K ⊞ K^⊥ ≅ H` in
     `PolarizableHodgeStructureCat n` (and via `mixed`, in `MixedHodgeStructureCat`).
   - Application to the kernel `K = ker f` of a morphism of polarized Hodge structures,
     splitting `H` as `K ⊕ K^⊥` with `f` injective on the complement `K^⊥` and having the same rational image as `f`.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep

open TauCeti TauCeti.Hodge CategoryTheory Limits
open scoped TensorProduct ComplexOrder

universe u v w u' v' w' u'' v'' w''

/-! ## Part 1: Proposition 2.2 — Mixed Hodge Strictness, Graded Exactness, and Hodge Intervals -/

section MixedStrictnessAndIntervals

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable {V''ℤ : Type u''} {V''ℚ : Type v''} {V''ℂ : Type w''}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable [AddCommGroup V''ℤ] [AddCommGroup V''ℚ] [Module ℚ V''ℚ]
variable [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {h''ℚ : IsBaseChange ℚ ι''ℚ} {h''ℂ : IsBaseChange ℂ ι''ℂ}

/-! ### 1.1 Deligne Bigrading vs. Pure Graded Hodge Pieces -/

/-- The quotient projection from `WC (p + q)` to `Gr^W_{p+q}` restricts to a `ℂ`-linear
equivalence between Deligne's bigrading piece `I^{p,q}` and the pure Hodge component `H^{p,q}`
of `complexGradedHodgeStructure (p + q)`. -/
def deligneSplittingEquivGradedPiece (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) :
    mhs.deligneSplitting p q ≃ₗ[ℂ]
      (mhs.complexGradedHodgeStructure (p + q)).piece p := by
  let incl : mhs.deligneSplitting p q →ₗ[ℂ] mhs.WC (p + q) :=
    Submodule.inclusion (mhs.deligneSplitting_le_WC p q)
  let mkQ : mhs.WC (p + q) →ₗ[ℂ] weightGradedComplex mhs.WC (p + q) :=
    ((mhs.WC (p + q - 1)).submoduleOf (mhs.WC (p + q))).mkQ
  have hmem : ∀ x : mhs.deligneSplitting p q,
      mkQ (incl x) ∈ (mhs.complexGradedHodgeStructure (p + q)).piece p := by
    intro x
    rw [← mhs.map_deligneSplitting_eq_piece p q]
    exact ⟨incl x, x.2, rfl⟩
  let φ : mhs.deligneSplitting p q →ₗ[ℂ]
      (mhs.complexGradedHodgeStructure (p + q)).piece p :=
    (mkQ.comp incl).codRestrict _ hmem
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    have hmk : mkQ (incl (x - y)) = 0 := by
      have hv : mkQ (incl x) = mkQ (incl y) := congrArg Subtype.val hxy
      rw [map_sub, map_sub, hv, sub_self]
    have hlow : ((x - y : mhs.deligneSplitting p q) : Vℂ) ∈ mhs.WC (p + q - 1) := by
      have hker := (Submodule.Quotient.mk_eq_zero _).mp hmk
      exact hker
    have hzero : ((x - y : mhs.deligneSplitting p q) : Vℂ) = 0 :=
      Submodule.disjoint_def.mp (mhs.deligneSplitting_disjoint_WC p q) _ (x - y).2 hlow
    exact sub_eq_zero.mp (Subtype.ext hzero)
  · rintro ⟨z, hz⟩
    rw [← mhs.map_deligneSplitting_eq_piece p q] at hz
    rcases hz with ⟨y, hy, rfl⟩
    exact ⟨⟨(y : Vℂ), hy⟩, Subtype.ext rfl⟩

/-- Mixed Hodge number `h^{p,q}(M) = dim_ℂ H^{p,q}(Gr^W_{p+q} M)`. -/
def hodgeNumberMixed (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) : ℕ :=
  (mhs.complexGradedHodgeStructure (p + q)).hodgeNumber p

/-- The mixed Hodge number `h^{p,q}` equals the complex dimension of Deligne's piece `I^{p,q}`. -/
theorem hodgeNumberMixed_eq_finrank_deligneSplitting (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) :
    hodgeNumberMixed mhs p q = Module.finrank ℂ (mhs.deligneSplitting p q) := by
  rw [hodgeNumberMixed, HodgeStructureOn.hodgeNumber_def]
  exact (deligneSplittingEquivGradedPiece mhs p q).finrank_eq.symm

/-- Deligne's piece `I^{p,q}` vanishes if and only if the pure Hodge component `H^{p,q}` of
`Gr^W_{p+q}` vanishes. -/
theorem deligneSplitting_eq_bot_iff_gradedPiece_eq_bot (mhs : MixedHodgeStructure hℚ hℂ)
    (p q : ℤ) :
    mhs.deligneSplitting p q = ⊥ ↔
      (mhs.complexGradedHodgeStructure (p + q)).piece p = ⊥ := by
  constructor
  · intro hbot
    rw [← mhs.map_deligneSplitting_eq_piece p q, hbot]
    change ((⊥ : Submodule ℂ Vℂ).comap (mhs.WC (p + q)).subtype).map _ = ⊥
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _),
      Submodule.map_bot]
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro x hx
    let y := deligneSplittingEquivGradedPiece mhs p q ⟨x, hx⟩
    have hval : (y : weightGradedComplex mhs.WC (p + q)) = 0 := by
      let z : weightGradedComplex mhs.WC (p + q) := y.1
      have hz : z ∈ (mhs.complexGradedHodgeStructure (p + q)).piece p := y.2
      rw [hbot, Submodule.mem_bot] at hz
      exact hz
    have h0 : y = 0 := Subtype.ext hval
    exact congrArg Subtype.val ((deligneSplittingEquivGradedPiece mhs p q).map_eq_zero_iff.mp h0)

/-! ### 1.2 Complexification of Exactness, Injectivity, and Surjectivity -/

/-- Exactness of rational maps of mixed Hodge structures passes to their complexifications. -/
theorem range_toLinearMap_eq_ker_toLinearMap
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) :
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap := by
  rw [f.range_toLinearMap, g.ker_toLinearMap, hfg]

/-- Injectivity of a rational morphism of mixed Hodge structures passes to complexification. -/
theorem injective_toLinearMap_of_injective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Injective f.toRatLinearMap) :
    Function.Injective f.toLinearMap := by
  rw [← LinearMap.ker_eq_bot, f.ker_toLinearMap, LinearMap.ker_eq_bot.mpr hf,
    rationalToComplexSubmodule_bot]

/-- Surjectivity of a rational morphism of mixed Hodge structures passes to complexification. -/
theorem surjective_toLinearMap_of_surjective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Surjective f.toRatLinearMap) :
    Function.Surjective f.toLinearMap := by
  rw [← LinearMap.range_eq_top, f.range_toLinearMap, LinearMap.range_eq_top.mpr hf,
    rationalToComplexSubmodule_top]

/-! ### 1.3 Restriction of Morphisms to `W_k`, `F^p`, `I^{p,q}`, and `Gr_F^p` -/

/-- Restriction of a morphism of mixed Hodge structures to the `k`-th rational weight step `W_k`. -/
def restrictWQ {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (k : ℤ) : A.WQ k →ₗ[ℚ] B.WQ k :=
  f.toRatLinearMap.restrict fun x hx ↦ f.map_mem_WQ k x hx

/-- Restriction of a morphism of mixed Hodge structures to the `p`-th Hodge filtration step `F^p`. -/
def restrictF {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (p : ℤ) : A.F p →ₗ[ℂ] B.F p :=
  f.toLinearMap.restrict fun x hx ↦ f.map_F_le p ⟨x, hx, rfl⟩

/-- Restriction of a morphism of mixed Hodge structures to Deligne's bigrading piece `I^{p,q}`. -/
def restrictDeligne {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (p q : ℤ) : A.deligneSplitting p q →ₗ[ℂ] B.deligneSplitting p q :=
  f.toLinearMap.restrict fun _ hx ↦ f.map_mem_deligneSplitting p q hx

/-- The `p`-th Hodge-filtration graded piece `Gr_F^p(M) = F^p / F^{p+1}`. -/
abbrev hodgeGraded (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) : Type w :=
  (mhs.F p) ⧸ ((mhs.F (p + 1)).submoduleOf (mhs.F p))

/-- The map induced by a morphism of mixed Hodge structures on `Gr_F^p = F^p / F^{p+1}`. -/
def mapGradedF {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (p : ℤ) : hodgeGraded A p →ₗ[ℂ] hodgeGraded B p :=
  Submodule.mapQ ((A.F (p + 1)).submoduleOf (A.F p))
    ((B.F (p + 1)).submoduleOf (B.F p))
    (restrictF f p) (by
      intro x hx
      rw [Submodule.mem_comap, Submodule.submoduleOf, Submodule.mem_comap]
      exact f.map_F_le (p + 1) ⟨(x : Vℂ), hx, rfl⟩)

@[simp]
theorem mapGradedF_mk {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (p : ℤ) (x : A.F p) :
    mapGradedF f p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (restrictF f p x) :=
  rfl

/-! ### 1.4 Strictness Exactness Theorems for `W_k`, `F^p`, `I^{p,q}`, `Gr^W_k`, and `Gr_F^p` -/

/-- **Strictness exactness on `W_k`:** an exact sequence of mixed Hodge structures remains exact
upon taking the `k`-th rational weight filtration step `W_k`. -/
theorem exact_restrictWQ_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (k : ℤ) :
    LinearMap.range (restrictWQ f k) = LinearMap.ker (restrictWQ g k) := by
  ext ⟨b, hb⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, hab⟩
    change g.toRatLinearMap b = 0
    have hmem : b ∈ LinearMap.ker g.toRatLinearMap := by
      rw [← hfg]
      exact ⟨a, hab⟩
    exact hmem
  · intro hgb
    have hmem : b ∈ LinearMap.range f.toRatLinearMap ⊓ B.WQ k :=
      ⟨by rw [hfg]; exact hgb, hb⟩
    rw [f.range_inf_WQ_eq_map_WQ k] at hmem
    rcases hmem with ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- Injectivity passes to `W_k`. -/
theorem injective_restrictWQ_of_injective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Injective f.toRatLinearMap) (k : ℤ) :
    Function.Injective (restrictWQ f k) := by
  intro x y hxy
  exact Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Surjectivity passes to `W_k` by Deligne strictness (`range_inf_WQ_eq_map_WQ`). -/
theorem surjective_restrictWQ_of_surjective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Surjective f.toRatLinearMap) (k : ℤ) :
    Function.Surjective (restrictWQ f k) := by
  rintro ⟨b, hb⟩
  have hmem : b ∈ LinearMap.range f.toRatLinearMap ⊓ B.WQ k := ⟨hf b, hb⟩
  rw [f.range_inf_WQ_eq_map_WQ k] at hmem
  rcases hmem with ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- **Strictness exactness on `F^p`:** an exact sequence of mixed Hodge structures remains exact
upon taking the `p`-th Hodge filtration step `F^p`. -/
theorem exact_restrictF_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (p : ℤ) :
    LinearMap.range (restrictF f p) = LinearMap.ker (restrictF g p) := by
  have hfgC := range_toLinearMap_eq_ker_toLinearMap f g hfg
  ext ⟨b, hb⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, hab⟩
    change g.toLinearMap b = 0
    have hmem : b ∈ LinearMap.ker g.toLinearMap := by
      rw [← hfgC]
      exact ⟨a, hab⟩
    exact hmem
  · intro hgb
    have hmem : b ∈ LinearMap.range f.toLinearMap ⊓ B.F p :=
      ⟨by rw [hfgC]; exact hgb, hb⟩
    rw [f.range_inf_F_eq_map_F p] at hmem
    rcases hmem with ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- **Strictness on Deligne's bigrading piece `I^{p,q}`:**
`im f ∩ I^{p,q}(B) = f(I^{p,q}(A))`. -/
theorem range_inf_deligneSplitting_eq_map_deligneSplitting
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (p q : ℤ) :
    LinearMap.range f.toLinearMap ⊓ B.deligneSplitting p q =
      (A.deligneSplitting p q).map f.toLinearMap := by
  simpa only [iSup_iSup_eq_left, MixedHodgeStructure.deligneSplittingFamily_apply] using
    f.range_inf_iSup_deligneSplittingFamily_eq_map_iSup (fun rs ↦ rs = (p, q))

/-- **Exactness of Deligne's bigrading pieces `I^{p,q}`:** an exact sequence of mixed Hodge
structures remains exact on every bigraded summand `I^{p,q}`. -/
theorem exact_restrictDeligne_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (p q : ℤ) :
    LinearMap.range (restrictDeligne f p q) = LinearMap.ker (restrictDeligne g p q) := by
  have hfgC := range_toLinearMap_eq_ker_toLinearMap f g hfg
  ext ⟨b, hb⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, hab⟩
    change g.toLinearMap b = 0
    have hmem : b ∈ LinearMap.ker g.toLinearMap := by
      rw [← hfgC]
      exact ⟨a, hab⟩
    exact hmem
  · intro hgb
    have hmem : b ∈ LinearMap.range f.toLinearMap ⊓ B.deligneSplitting p q :=
      ⟨by rw [hfgC]; exact hgb, hb⟩
    rw [range_inf_deligneSplitting_eq_map_deligneSplitting f p q] at hmem
    rcases hmem with ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- **Exactness of `Gr^W_k` over `ℚ` (injectivity half):** if `f` is injective, then
`f.gradedMap k : Gr^W_k(A) → Gr^W_k(B)` is injective by weight strictness. -/
theorem injective_gradedMap_of_injective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Injective f.toRatLinearMap) (k : ℤ) :
    Function.Injective (f.gradedMap k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, f.gradedMap_mk, Submodule.Quotient.mk_eq_zero] at hq
  have hlow : f.toRatLinearMap a ∈ LinearMap.range f.toRatLinearMap ⊓ B.WQ (k - 1) :=
    ⟨⟨a, rfl⟩, hq⟩
  rw [f.range_inf_WQ_eq_map_WQ (k - 1)] at hlow
  rcases hlow with ⟨a', ha', haa'⟩
  have heq : a' = a := hf haa'
  rw [Submodule.Quotient.mk_eq_zero]
  change a ∈ A.WQ (k - 1)
  rwa [← heq]

/-- **Exactness of `Gr^W_k` over `ℚ` (middle exactness):** if `range f = ker g`, then
`range (f.gradedMap k) = ker (g.gradedMap k)` by Deligne strictness of `f` and `g`. -/
theorem exact_gradedMap_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (k : ℤ) :
    LinearMap.range (f.gradedMap k) = LinearMap.ker (g.gradedMap k) := by
  ext q
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [f.gradedMap_mk] at hq'
    rw [LinearMap.mem_ker, ← hq', g.gradedMap_mk, Submodule.Quotient.mk_eq_zero]
    have hzero : g.toRatLinearMap (f.toRatLinearMap a) = 0 := by
      have : f.toRatLinearMap a ∈ LinearMap.ker g.toRatLinearMap := by
        rw [← hfg]
        exact ⟨a, rfl⟩
      exact this
    change g.toRatLinearMap (f.toRatLinearMap a) ∈ C.WQ (k - 1)
    rw [hzero]
    exact (C.WQ (k - 1)).zero_mem
  · intro hker
    rw [LinearMap.mem_ker, g.gradedMap_mk, Submodule.Quotient.mk_eq_zero] at hker
    have hlow : g.toRatLinearMap b ∈ LinearMap.range g.toRatLinearMap ⊓ C.WQ (k - 1) :=
      ⟨⟨b, rfl⟩, hker⟩
    rw [g.range_inf_WQ_eq_map_WQ (k - 1)] at hlow
    rcases hlow with ⟨b', hb', hgb'⟩
    have hdiff_ker : b - b' ∈ LinearMap.ker g.toRatLinearMap := by
      rw [LinearMap.mem_ker, map_sub, hgb', sub_self]
    have hb'_k : b' ∈ B.WQ k := B.WQ_monotone (by omega : k - 1 ≤ k) hb'
    have hdiff_W : b - b' ∈ LinearMap.range f.toRatLinearMap ⊓ B.WQ k :=
      ⟨by rw [hfg]; exact hdiff_ker, (B.WQ k).sub_mem hb hb'_k⟩
    rw [f.range_inf_WQ_eq_map_WQ k] at hdiff_W
    rcases hdiff_W with ⟨a, ha, hfa⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    rw [f.gradedMap_mk, Submodule.Quotient.eq]
    change f.toRatLinearMap a - b ∈ B.WQ (k - 1)
    have hsub : f.toRatLinearMap a - b = -b' := by
      rw [hfa]; abel
    rw [hsub]
    exact (B.WQ (k - 1)).neg_mem hb'

/-- **Exactness of `Gr^W_k` over `ℚ` (surjectivity half):** if `g` is surjective, then
`g.gradedMap k : Gr^W_k(B) → Gr^W_k(C)` is surjective by weight strictness. -/
theorem surjective_gradedMap_of_surjective
    {B : MixedHodgeStructure h'ℚ h'ℂ} {C : MixedHodgeStructure h''ℚ h''ℂ}
    (g : B.Hom C) (hg : Function.Surjective g.toRatLinearMap) (k : ℤ) :
    Function.Surjective (g.gradedMap k) := by
  intro q
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hmem : c ∈ LinearMap.range g.toRatLinearMap ⊓ C.WQ k := ⟨hg c, hc⟩
  rw [g.range_inf_WQ_eq_map_WQ k] at hmem
  rcases hmem with ⟨b, hb, rfl⟩
  exact ⟨Submodule.Quotient.mk ⟨b, hb⟩, g.gradedMap_mk k ⟨b, hb⟩⟩

/-- **Short exactness of `Gr^W_k` over `ℚ`:** a short exact sequence `0 → A → B → C → 0` of
mixed Hodge structures induces a short exact sequence `0 → Gr^W_k(A) → Gr^W_k(B) → Gr^W_k(C) → 0`
on every weight-graded piece. -/
theorem shortExact_gradedMap_of_shortExact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hf : Function.Injective f.toRatLinearMap)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    (hg : Function.Surjective g.toRatLinearMap) (k : ℤ) :
    Function.Injective (f.gradedMap k) ∧
      LinearMap.range (f.gradedMap k) = LinearMap.ker (g.gradedMap k) ∧
      Function.Surjective (g.gradedMap k) :=
  ⟨injective_gradedMap_of_injective f hf k,
   exact_gradedMap_of_exact f g hfg k,
   surjective_gradedMap_of_surjective g hg k⟩

/-- **Exactness of `Gr^W_k` over `ℂ` (injectivity half):** `f.complexGradedMap k` is injective
whenever `f` is injective. -/
theorem injective_complexGradedMap_of_injective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Injective f.toRatLinearMap) (k : ℤ) :
    Function.Injective (f.complexGradedMap k) := by
  have hfC := injective_toLinearMap_of_injective f hf
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, f.complexGradedMap_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    f.coe_restrictWC_apply] at hq
  have hlow : f.toLinearMap a ∈ LinearMap.range f.toLinearMap ⊓ B.WC (k - 1) :=
    ⟨⟨a, rfl⟩, hq⟩
  rw [f.range_inf_WC_eq_map_WC (k - 1)] at hlow
  rcases hlow with ⟨a', ha', haa'⟩
  have heq : a' = a := hfC haa'
  rw [Submodule.Quotient.mk_eq_zero]
  change a ∈ A.WC (k - 1)
  rwa [← heq]

/-- **Exactness of `Gr^W_k` over `ℂ` (middle exactness):** `f.complexGradedMap k` and
`g.complexGradedMap k` are exact at the middle term whenever `range f = ker g`. -/
theorem exact_complexGradedMap_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (k : ℤ) :
    LinearMap.range (f.complexGradedMap k) = LinearMap.ker (g.complexGradedMap k) := by
  have hfgC := range_toLinearMap_eq_ker_toLinearMap f g hfg
  ext q
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [f.complexGradedMap_mk] at hq'
    rw [LinearMap.mem_ker, ← hq', g.complexGradedMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      g.coe_restrictWC_apply, f.coe_restrictWC_apply]
    have hzero : g.toLinearMap (f.toLinearMap a) = 0 := by
      have : f.toLinearMap a ∈ LinearMap.ker g.toLinearMap := by
        rw [← hfgC]
        exact ⟨a, rfl⟩
      exact this
    change g.toLinearMap (f.toLinearMap a) ∈ C.WC (k - 1)
    rw [hzero]
    exact (C.WC (k - 1)).zero_mem
  · intro hker
    rw [LinearMap.mem_ker, g.complexGradedMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      g.coe_restrictWC_apply] at hker
    have hlow : g.toLinearMap b ∈ LinearMap.range g.toLinearMap ⊓ C.WC (k - 1) :=
      ⟨⟨b, rfl⟩, hker⟩
    rw [g.range_inf_WC_eq_map_WC (k - 1)] at hlow
    rcases hlow with ⟨b', hb', hgb'⟩
    have hdiff_ker : b - b' ∈ LinearMap.ker g.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, hgb', sub_self]
    have hb'_k : b' ∈ B.WC k := B.WC_monotone (by omega : k - 1 ≤ k) hb'
    have hdiff_W : b - b' ∈ LinearMap.range f.toLinearMap ⊓ B.WC k :=
      ⟨by rw [hfgC]; exact hdiff_ker, (B.WC k).sub_mem hb hb'_k⟩
    rw [f.range_inf_WC_eq_map_WC k] at hdiff_W
    rcases hdiff_W with ⟨a, ha, hfa⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    rw [f.complexGradedMap_mk, Submodule.Quotient.eq,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_sub, f.coe_restrictWC_apply]
    change f.toLinearMap a - b ∈ B.WC (k - 1)
    have hsub : f.toLinearMap a - b = -b' := by
      rw [hfa]; abel
    rw [hsub]
    exact (B.WC (k - 1)).neg_mem hb'

/-- **Exactness of `Gr^W_k` over `ℂ` (surjectivity half).** -/
theorem surjective_complexGradedMap_of_surjective
    {B : MixedHodgeStructure h'ℚ h'ℂ} {C : MixedHodgeStructure h''ℚ h''ℂ}
    (g : B.Hom C) (hg : Function.Surjective g.toRatLinearMap) (k : ℤ) :
    Function.Surjective (g.complexGradedMap k) := by
  have hgC := surjective_toLinearMap_of_surjective g hg
  intro q
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hmem : c ∈ LinearMap.range g.toLinearMap ⊓ C.WC k := ⟨hgC c, hc⟩
  rw [g.range_inf_WC_eq_map_WC k] at hmem
  rcases hmem with ⟨b, hb, rfl⟩
  refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, ?_⟩
  rw [g.complexGradedMap_mk]
  congr 1
  exact Subtype.ext (g.coe_restrictWC_apply k ⟨b, hb⟩)

/-- **Exactness of `Gr_F^p` (injectivity half):** if `f` is injective, then
`mapGradedF f p : Gr_F^p(A) → Gr_F^p(B)` is injective by Hodge filtration strictness. -/
theorem injective_mapGradedF_of_injective
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    (f : A.Hom B) (hf : Function.Injective f.toRatLinearMap) (p : ℤ) :
    Function.Injective (mapGradedF f p) := by
  have hfC := injective_toLinearMap_of_injective f hf
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, mapGradedF_mk, Submodule.Quotient.mk_eq_zero] at hq
  have hhigh : f.toLinearMap a ∈ LinearMap.range f.toLinearMap ⊓ B.F (p + 1) :=
    ⟨⟨a, rfl⟩, hq⟩
  rw [f.range_inf_F_eq_map_F (p + 1)] at hhigh
  rcases hhigh with ⟨a', ha', haa'⟩
  have heq : a' = a := hfC haa'
  rw [Submodule.Quotient.mk_eq_zero]
  change a ∈ A.F (p + 1)
  rwa [← heq]

/-- **Exactness of `Gr_F^p` (middle exactness):** if `range f = ker g`, then
`range (mapGradedF f p) = ker (mapGradedF g p)` by Hodge filtration strictness. -/
theorem exact_mapGradedF_of_exact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) (p : ℤ) :
    LinearMap.range (mapGradedF f p) = LinearMap.ker (mapGradedF g p) := by
  have hfgC := range_toLinearMap_eq_ker_toLinearMap f g hfg
  ext q
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [mapGradedF_mk] at hq'
    rw [LinearMap.mem_ker, ← hq', mapGradedF_mk, Submodule.Quotient.mk_eq_zero]
    have hzero : g.toLinearMap (f.toLinearMap a) = 0 := by
      have : f.toLinearMap a ∈ LinearMap.ker g.toLinearMap := by
        rw [← hfgC]
        exact ⟨a, rfl⟩
      exact this
    change g.toLinearMap (f.toLinearMap a) ∈ C.F (p + 1)
    rw [hzero]
    exact (C.F (p + 1)).zero_mem
  · intro hker
    rw [LinearMap.mem_ker, mapGradedF_mk, Submodule.Quotient.mk_eq_zero] at hker
    have hhigh : g.toLinearMap b ∈ LinearMap.range g.toLinearMap ⊓ C.F (p + 1) :=
      ⟨⟨b, rfl⟩, hker⟩
    rw [g.range_inf_F_eq_map_F (p + 1)] at hhigh
    rcases hhigh with ⟨b', hb', hgb'⟩
    have hdiff_ker : b - b' ∈ LinearMap.ker g.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, hgb', sub_self]
    have hb'_p : b' ∈ B.F p := B.F_antitone (by omega : p ≤ p + 1) hb'
    have hdiff_F : b - b' ∈ LinearMap.range f.toLinearMap ⊓ B.F p :=
      ⟨by rw [hfgC]; exact hdiff_ker, (B.F p).sub_mem hb hb'_p⟩
    rw [f.range_inf_F_eq_map_F p] at hdiff_F
    rcases hdiff_F with ⟨a, ha, hfa⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    rw [mapGradedF_mk, Submodule.Quotient.eq]
    change f.toLinearMap a - b ∈ B.F (p + 1)
    have hsub : f.toLinearMap a - b = -b' := by
      rw [hfa]; abel
    rw [hsub]
    exact (B.F (p + 1)).neg_mem hb'

/-- **Exactness of `Gr_F^p` (surjectivity half).** -/
theorem surjective_mapGradedF_of_surjective
    {B : MixedHodgeStructure h'ℚ h'ℂ} {C : MixedHodgeStructure h''ℚ h''ℂ}
    (g : B.Hom C) (hg : Function.Surjective g.toRatLinearMap) (p : ℤ) :
    Function.Surjective (mapGradedF g p) := by
  have hgC := surjective_toLinearMap_of_surjective g hg
  intro q
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hmem : c ∈ LinearMap.range g.toLinearMap ⊓ C.F p := ⟨hgC c, hc⟩
  rw [g.range_inf_F_eq_map_F p] at hmem
  rcases hmem with ⟨b, hb, rfl⟩
  exact ⟨Submodule.Quotient.mk ⟨b, hb⟩, mapGradedF_mk g p ⟨b, hb⟩⟩

/-- **Short exactness of `Gr_F^p`:** a short exact sequence `0 → A → B → C → 0` of mixed Hodge
structures induces a short exact sequence `0 → Gr_F^p(A) → Gr_F^p(B) → Gr_F^p(C) → 0` on every
Hodge-graded piece. -/
theorem shortExact_mapGradedF_of_shortExact
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hf : Function.Injective f.toRatLinearMap)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    (hg : Function.Surjective g.toRatLinearMap) (p : ℤ) :
    Function.Injective (mapGradedF f p) ∧
      LinearMap.range (mapGradedF f p) = LinearMap.ker (mapGradedF g p) ∧
      Function.Surjective (mapGradedF g p) :=
  ⟨injective_mapGradedF_of_injective f hf p,
   exact_mapGradedF_of_exact f g hfg p,
   surjective_mapGradedF_of_surjective g hg p⟩

/-! ### 1.5 Tate Twists of `MixedHodgeStructure` -/

/-- Shifting Deligne's bigrading by `(m, m)` produces a Hodge bigrading for the `m`-th Tate
twist `W'_k = W_{k + 2m}`, `F'^p = F^{p + m}`. -/
theorem isHodgeBigrading_tateTwist (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    IsHodgeBigrading hℚ hℂ (fun k ↦ mhs.WQ (k + 2 * m)) (fun p ↦ mhs.F (p + m))
      (fun pq ↦ mhs.deligneSplitting (pq.1 + m) (pq.2 + m)) where
  iSupIndep := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun pq ↦ (pq.1 + m, pq.2 + m)
        invFun := fun pq ↦ (pq.1 - m, pq.2 - m)
        left_inv := fun ⟨p, q⟩ ↦ by ext <;> simp
        right_inv := fun ⟨p, q⟩ ↦ by ext <;> simp }
    have hfun : (fun pq : ℤ × ℤ ↦ mhs.deligneSplitting (pq.1 + m) (pq.2 + m)) =
        mhs.deligneSplittingFamily ∘ e := by
      funext pq
      exact (mhs.deligneSplittingFamily_apply (pq.1 + m, pq.2 + m)).symm
    rw [hfun]
    exact mhs.iSupIndep_deligneSplittingFamily.comp e.injective
  rationalToComplexSubmodule_eq_iSup k := by
    change mhs.WC (k + 2 * m) = _
    rw [mhs.WC_eq_iSup_deligneSplitting (k + 2 * m)]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun rs hrs ↦ ?_
      have hle : (rs.1 - m) + (rs.2 - m) ≤ k := by omega
      refine le_iSup₂_of_le (rs.1 - m, rs.2 - m) hle ?_
      simp only [sub_add_cancel, le_rfl]
    · refine iSup₂_le fun pq hpq ↦ ?_
      refine le_iSup₂_of_le (pq.1 + m, pq.2 + m) (by omega) le_rfl
  F_eq_iSup p := by
    rw [mhs.F_eq_iSup_deligneSplitting (p + m)]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun rs hrs ↦ ?_
      have hle : p ≤ rs.1 - m := by omega
      refine le_iSup₂_of_le (rs.1 - m, rs.2 - m) hle ?_
      simp only [sub_add_cancel, le_rfl]
    · refine iSup₂_le fun pq hpq ↦ ?_
      refine le_iSup₂_of_le (pq.1 + m, pq.2 + m) (by omega) le_rfl
  map_latticeConj_le pq := by
    rcases pq with ⟨p, q⟩
    have h := mhs.isHodgeBigrading_deligneSplittingFamily.map_latticeConj_le (p + m, q + m)
    have hidx : p + m + (q + m) - 1 = p + q - 1 + 2 * m := by ring
    simpa only [MixedHodgeStructure.deligneSplittingFamily_apply, Prod.swap_prod_mk, hidx] using h

/-- **Tate twist `M(m)` of a `MixedHodgeStructure`:** shifts the rational weight filtration by
`2m` (`W_k(M(m)) = W_{k+2m}(M)`) and the Hodge filtration by `m` (`F^p(M(m)) = F^{p+m}(M)`). -/
def tateTwistMHS (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    MixedHodgeStructure hℚ hℂ :=
  MixedHodgeStructure.ofIsHodgeBigrading (isHodgeBigrading_tateTwist mhs m)
    (by
      obtain ⟨k, hk⟩ := mhs.WQ_top
      exact ⟨k - 2 * m, by simpa only [sub_add_cancel] using hk⟩)
    (by
      obtain ⟨k, hk⟩ := mhs.WQ_bot
      exact ⟨k - 2 * m, by simpa only [sub_add_cancel] using hk⟩)
    (by
      obtain ⟨p, hp⟩ := mhs.F_top
      exact ⟨p - m, by simpa only [sub_add_cancel] using hp⟩)
    (by
      obtain ⟨p, hp⟩ := mhs.F_bot
      exact ⟨p - m, by simpa only [sub_add_cancel] using hp⟩)

@[simp]
theorem tateTwistMHS_WQ (mhs : MixedHodgeStructure hℚ hℂ) (m k : ℤ) :
    (tateTwistMHS mhs m).WQ k = mhs.WQ (k + 2 * m) := by
  rw [tateTwistMHS, MixedHodgeStructure.ofIsHodgeBigrading_WQ]

@[simp]
theorem tateTwistMHS_F (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ) :
    (tateTwistMHS mhs m).F p = mhs.F (p + m) := by
  rw [tateTwistMHS, MixedHodgeStructure.ofIsHodgeBigrading_F]

@[simp]
theorem tateTwistMHS_WC (mhs : MixedHodgeStructure hℚ hℂ) (m k : ℤ) :
    (tateTwistMHS mhs m).WC k = mhs.WC (k + 2 * m) := by
  rw [MixedHodgeStructure.WC_def, MixedHodgeStructure.WC_def, tateTwistMHS_WQ]

@[simp]
theorem tateTwistMHS_conjF (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ) :
    (tateTwistMHS mhs m).conjF p = mhs.conjF (p + m) := by
  rw [MixedHodgeStructure.conjF_def, MixedHodgeStructure.conjF_def, tateTwistMHS_F]

/-- Deligne's bigrading shifts by `(m, m)` under the `m`-th Tate twist:
`I^{p,q}(M(m)) = I^{p+m, q+m}(M)`. -/
@[simp]
theorem tateTwistMHS_deligneSplitting (mhs : MixedHodgeStructure hℚ hℂ) (m p q : ℤ) :
    (tateTwistMHS mhs m).deligneSplitting p q = mhs.deligneSplitting (p + m) (q + m) := by
  rw [MixedHodgeStructure.deligneSplitting_def, MixedHodgeStructure.deligneSplitting_def]
  have h1 : p + q + 2 * m = p + m + (q + m) := by ring
  have h2 : ∀ j : ℕ, q - (j : ℤ) - 1 + m = q + m - (j : ℤ) - 1 := fun j ↦ by ring
  have h3 : ∀ j : ℕ, p + q - (j : ℤ) - 2 + 2 * m = p + m + (q + m) - (j : ℤ) - 2 :=
    fun j ↦ by ring
  simp only [tateTwistMHS_F, tateTwistMHS_WC, tateTwistMHS_conjF, h1, h2, h3]

/-! ### 1.6 Hodge-Number Intervals `[lo, hi]` and Proposition 2.2 -/

/-- A mixed Hodge structure `mhs` has **Hodge-number interval `[lo, hi]`** if every nonzero
Deligne bigrading piece `I^{p,q}` has both Hodge indices `p, q ∈ [lo, hi]`. -/
def HasHodgeInterval (mhs : MixedHodgeStructure hℚ hℂ) (lo hi : ℤ) : Prop :=
  ∀ p q : ℤ, mhs.deligneSplitting p q ≠ ⊥ → lo ≤ p ∧ p ≤ hi ∧ lo ≤ q ∧ q ≤ hi

/-- Equivalent formulation of `HasHodgeInterval` in terms of the pure graded pieces
`H^{p, k-p}(Gr^W_k M)`. -/
theorem hasHodgeInterval_iff_gradedPiece (mhs : MixedHodgeStructure hℚ hℂ) (lo hi : ℤ) :
    HasHodgeInterval mhs lo hi ↔
      ∀ k p : ℤ, (mhs.complexGradedHodgeStructure k).piece p ≠ ⊥ →
        lo ≤ p ∧ p ≤ hi ∧ lo ≤ k - p ∧ k - p ≤ hi := by
  constructor
  · intro h k p hp
    have hI : mhs.deligneSplitting p (k - p) ≠ ⊥ := by
      intro hbot
      apply hp
      have hpiece := (deligneSplitting_eq_bot_iff_gradedPiece_eq_bot mhs p (k - p)).mp hbot
      have hk : p + (k - p) = k := by omega
      rw [hk] at hpiece
      exact hpiece
    exact h p (k - p) hI
  · intro h p q hI
    have hp : (mhs.complexGradedHodgeStructure (p + q)).piece p ≠ ⊥ := by
      intro hbot
      exact hI ((deligneSplitting_eq_bot_iff_gradedPiece_eq_bot mhs p q).mpr hbot)
    simpa only [add_sub_cancel_left] using h (p + q) p hp

/-- Enlarging the bounding interval preserves `HasHodgeInterval`. -/
theorem HasHodgeInterval.mono {mhs : MixedHodgeStructure hℚ hℂ} {lo hi lo' hi' : ℤ}
    (h : HasHodgeInterval mhs lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    HasHodgeInterval mhs lo' hi' := by
  intro p q hpq
  obtain ⟨h1, h2, h3, h4⟩ := h p q hpq
  exact ⟨hlo.trans h1, h2.trans hhi, hlo.trans h3, h4.trans hhi⟩

/-- A pure Hodge structure of weight `n`, viewed as a mixed Hodge structure, has Hodge-number
interval `[0, n]` if and only if it is effective (`F^0 = ⊤`). -/
theorem hasHodgeInterval_ofPure_iff_isEffective {n : ℤ} (hs : HodgeStructure hℂ n) :
    HasHodgeInterval (MixedHodgeStructure.ofPure hℚ hℂ hs) 0 n ↔ hs.IsEffective := by
  constructor
  · intro h
    rw [HodgeStructureOn.isEffective_iff]
    refine top_unique ?_
    rw [← hs.iSup_piece_eq_top]
    refine iSup_le fun p ↦ ?_
    by_cases hp : hs.piece p = ⊥
    · rw [hp]; exact bot_le
    · have hI : (MixedHodgeStructure.ofPure hℚ hℂ hs).deligneSplitting p (n - p) ≠ ⊥ := by
        rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs (by omega)]
        exact hp
      have ⟨hp0, _, _, _⟩ := h p (n - p) hI
      exact (hs.piece_le_F p).trans (hs.F_antitone hp0)
  · intro heff p q hI
    by_cases hpq : p + q = n
    · rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs hpq] at hI
      have hp0 : 0 ≤ p := by
        by_contra hlt
        exact hI (heff.piece_eq_bot_of_neg (by omega))
      have hpn : p ≤ n := by
        by_contra hgt
        exact hI (heff.piece_eq_bot_of_weight_lt (by omega))
      exact ⟨hp0, hpn, by omega, by omega⟩
    · exact absurd (MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hℚ hℂ hs hpq) hI

/-- **Subobject stability of Hodge intervals:** any sub-mixed Hodge structure inherits the
Hodge-number interval `[lo, hi]`. -/
theorem HasHodgeInterval.substructure {mhs : MixedHodgeStructure hℚ hℂ}
    {U : Submodule ℚ Vℚ} (hU : mhs.IsSubstructure U) {lo hi : ℤ}
    (h : HasHodgeInterval mhs lo hi) :
    HasHodgeInterval hU.hodgeStructure lo hi := by
  intro p q hpq
  apply h p q
  intro hbot
  apply hpq
  rw [hU.hodgeStructure_deligneSplitting p q, hbot, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)]

/-- **Quotient stability of Hodge intervals:** any quotient mixed Hodge structure inherits the
Hodge-number interval `[lo, hi]`. -/
theorem HasHodgeInterval.quotient {mhs : MixedHodgeStructure hℚ hℂ}
    {U : Submodule ℚ Vℚ} (hU : mhs.IsSubstructure U) {lo hi : ℤ}
    (h : HasHodgeInterval mhs lo hi) :
    HasHodgeInterval hU.quotient lo hi := by
  intro p q hpq
  apply h p q
  intro hbot
  apply hpq
  rw [hU.quotient_deligneSplitting p q, hbot, Submodule.map_bot]

/-- **Extension stability of Hodge intervals (via Deligne strictness):** in any exact sequence
`A -f→ B -g→ C` of mixed Hodge structures, if both `A` and `C` have Hodge numbers in `[lo, hi]`,
then so does `B`. -/
theorem HasHodgeInterval.extension
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    {lo hi : ℤ} (hA : HasHodgeInterval A lo hi) (hC : HasHodgeInterval C lo hi) :
    HasHodgeInterval B lo hi := by
  intro p q hB
  by_contra hnot
  have hA0 : A.deligneSplitting p q = ⊥ := by
    by_contra hne
    exact hnot (hA p q hne)
  have hC0 : C.deligneSplitting p q = ⊥ := by
    by_contra hne
    exact hnot (hC p q hne)
  apply hB
  rw [Submodule.eq_bot_iff]
  intro b hb
  have hgb_mem : g.toLinearMap b ∈ C.deligneSplitting p q :=
    g.map_mem_deligneSplitting p q hb
  rw [hC0, Submodule.mem_bot] at hgb_mem
  have hb_ker : (⟨b, hb⟩ : B.deligneSplitting p q) ∈ LinearMap.ker (restrictDeligne g p q) :=
    Subtype.ext hgb_mem
  rw [← exact_restrictDeligne_of_exact f g hfg p q] at hb_ker
  rcases hb_ker with ⟨⟨a, ha⟩, hab⟩
  rw [hA0, Submodule.mem_bot] at ha
  have hval : f.toLinearMap a = b := congrArg Subtype.val hab
  rw [← hval, ha, map_zero]

/-- **Tate-twist shift of Hodge intervals:** twisting a mixed Hodge structure by `m` shifts its
Hodge-number interval `[lo, hi]` to `[lo - m, hi - m]`. -/
theorem HasHodgeInterval.tateTwist {mhs : MixedHodgeStructure hℚ hℂ} {lo hi : ℤ}
    (h : HasHodgeInterval mhs lo hi) (m : ℤ) :
    HasHodgeInterval (tateTwistMHS mhs m) (lo - m) (hi - m) := by
  intro p q hpq
  rw [tateTwistMHS_deligneSplitting] at hpq
  obtain ⟨h1, h2, h3, h4⟩ := h (p + m) (q + m) hpq
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Pure Hodge tensor-product interval preservation (`TensorProduct.Basic`):** if pure Hodge
structures `hs₁` and `hs₂` have Hodge components supported in `[lo₁, hi₁]` and `[lo₂, hi₂]`,
then `hs₁.tensorProduct hs₂` has Hodge components supported in `[lo₁ + lo₂, hi₁ + hi₂]`. -/
theorem tensorProduct_piece_eq_bot_outside
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n₁ n₂ : ℤ}
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂)
    {lo₁ hi₁ lo₂ hi₂ p : ℤ}
    (h₁ : ∀ r, hs₁.piece r ≠ ⊥ → lo₁ ≤ r ∧ r ≤ hi₁)
    (h₂ : ∀ s, hs₂.piece s ≠ ⊥ → lo₂ ≤ s ∧ s ≤ hi₂)
    (hp : p < lo₁ + lo₂ ∨ hi₁ + hi₂ < p) :
    (hs₁.tensorProduct hs₂).piece p = ⊥ := by
  rw [hs₁.tensorProduct_piece_eq_iSup hs₂ p]
  refine le_bot_iff.mp (iSup_le fun r ↦ ?_)
  by_cases hr : hs₁.piece r = ⊥
  · rw [hr, Submodule.map₂_bot_left]
  · have hrb := h₁ r hr
    have hsr : hs₂.piece (p - r) = ⊥ := by
      by_contra hsne
      have hsb := h₂ (p - r) hsne
      omega
    rw [hsr, Submodule.map₂_bot_right]

/-- **Proposition 2.2 (Mixed Hodge Strictness & Spectral-Sequence Hodge-Number Interval `[0, min(a, n)]`):**
For any `MixedHodgeStructure`s:
1. Exact sequences induce exact sequences on `Gr^W_k` (over `ℚ` and `ℂ`), `Gr_F^p`, and `I^{p,q}`.
2. Hodge-number intervals are preserved by subobjects, quotients, and extensions.
3. For natural numbers `a, n, r, q` with `r + q ≤ min a n`, twisting a mixed Hodge structure
   with Hodge numbers in `[0, min(a - r - q, n - r - q)]` by `(-q)` places all Hodge numbers
   in `[q, min(a - r, n - r)] ⊆ [0, min(a, n)]`. -/
theorem prop_2_2_mhs_strictness_and_hodge_interval
    {A : MixedHodgeStructure hℚ hℂ} {B : MixedHodgeStructure h'ℚ h'ℂ}
    {C : MixedHodgeStructure h''ℚ h''ℂ}
    (f : A.Hom B) (g : B.Hom C)
    (hf : Function.Injective f.toRatLinearMap)
    (hfg : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    (hg : Function.Surjective g.toRatLinearMap)
    (a n r q : ℕ) (hrq : r + q ≤ min a n)
    (hA : HasHodgeInterval A 0 ((min (a - r - q) (n - r - q) : ℕ) : ℤ))
    (hC : HasHodgeInterval C 0 ((min (a - r - q) (n - r - q) : ℕ) : ℤ)) :
    (∀ k : ℤ,
      Function.Injective (f.gradedMap k) ∧
      LinearMap.range (f.gradedMap k) = LinearMap.ker (g.gradedMap k) ∧
      Function.Surjective (g.gradedMap k)) ∧
    (∀ p : ℤ,
      Function.Injective (mapGradedF f p) ∧
      LinearMap.range (mapGradedF f p) = LinearMap.ker (mapGradedF g p) ∧
      Function.Surjective (mapGradedF g p)) ∧
    HasHodgeInterval (tateTwistMHS B (-(q : ℤ))) (q : ℤ) ((min (a - r) (n - r) : ℕ) : ℤ) ∧
    HasHodgeInterval (tateTwistMHS B (-(q : ℤ))) 0 ((min a n : ℕ) : ℤ) := by
  have hB : HasHodgeInterval B 0 ((min (a - r - q) (n - r - q) : ℕ) : ℤ) :=
    HasHodgeInterval.extension f g hfg hA hC
  have htwist_raw := hB.tateTwist (-(q : ℤ))
  have hlo : (0 : ℤ) - -(q : ℤ) = (q : ℤ) := by ring
  have hhi : ((min (a - r - q) (n - r - q) : ℕ) : ℤ) - -(q : ℤ) =
      ((min (a - r) (n - r) : ℕ) : ℤ) := by
    omega
  rw [hlo, hhi] at htwist_raw
  have hbound : HasHodgeInterval (tateTwistMHS B (-(q : ℤ))) 0 ((min a n : ℕ) : ℤ) :=
    htwist_raw.mono (by omega) (by omega)
  exact ⟨fun k ↦ shortExact_gradedMap_of_shortExact f g hf hfg hg k,
    fun p ↦ shortExact_mapGradedF_of_shortExact f g hf hfg hg p,
    htwist_raw, hbound⟩

end MixedStrictnessAndIntervals

/-! ## Part 2: Theorem 6.5 — Boundary-Weight Strictness Induction on `MixedHodgeStructure` -/

section BoundaryWeightStrictnessInduction

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable {V''ℤ : Type u''} {V''ℚ : Type v''} {V''ℂ : Type w''}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable [AddCommGroup V''ℤ] [AddCommGroup V''ℚ] [Module ℚ V''ℚ]
variable [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {h''ℚ : IsBaseChange ℚ ι''ℚ} {h''ℂ : IsBaseChange ℂ ι''ℂ}

/-- **Theorem 6.5 (Weight-`k` Strictness Lift):** in an exact localization sequence
`M_c -ι→ M -res→ M_o` of `MixedHodgeStructure`s, if `x ∈ W_k M` has its restriction
`res(x)` in the span of `res '' G_o` for a family `G_o ⊆ W_k M`, then `x = ι(z) + y` with
`z ∈ W_k M_c` (strict weight preservation via `Mixed.Strictness`!) and `y ∈ span_ℚ G_o`. -/
theorem thm_6_5_weight_strictness_lift
    {M_c : MixedHodgeStructure hℚ hℂ} {M : MixedHodgeStructure h'ℚ h'ℂ}
    {M_o : MixedHodgeStructure h''ℚ h''ℂ}
    (ι : M_c.Hom M) (res : M.Hom M_o)
    (hexact : LinearMap.range ι.toRatLinearMap = LinearMap.ker res.toRatLinearMap)
    (k : ℤ) (G_o : Set (M.WQ k))
    {x : M.WQ k}
    (hx : restrictWQ res k x ∈ Submodule.span ℚ (restrictWQ res k '' G_o)) :
    ∃ z : M_c.WQ k, ∃ y ∈ Submodule.span ℚ G_o,
      x = restrictWQ ι k z + y := by
  rw [← Submodule.map_span] at hx
  rcases hx with ⟨y, hy, hyx⟩
  have hdiff_ker : x - y ∈ LinearMap.ker (restrictWQ res k) := by
    rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
  rw [← exact_restrictWQ_of_exact ι res hexact k] at hdiff_ker
  rcases hdiff_ker with ⟨z, hz⟩
  refine ⟨z, y, hy, ?_⟩
  rw [hz]
  abel

/-- **Theorem 6.5 (Single-Step Boundary-Weight Strictness Induction on `W_k`):**
Given a localization exact sequence `M_c -ι→ M -res→ M_o` of `MixedHodgeStructure`s and any
weight `k : ℤ` (in Theorem 6.5, `k = -(i : ℤ)` for weight-`-i` homology):
if `G_c ⊆ W_k M_c` spans `W_k M_c`, and `G_o ⊆ W_k M` has `res '' G_o` spanning the image of
`W_k M` in `W_k M_o` (in particular all of `W_k M_o` when `res` is surjective), then
`ι '' G_c ∪ G_o` spans all of `W_k M`. -/
theorem thm_6_5_boundary_weight_strictness_step
    {M_c : MixedHodgeStructure hℚ hℂ} {M : MixedHodgeStructure h'ℚ h'ℂ}
    {M_o : MixedHodgeStructure h''ℚ h''ℂ}
    (ι : M_c.Hom M) (res : M.Hom M_o)
    (hexact : LinearMap.range ι.toRatLinearMap = LinearMap.ker res.toRatLinearMap)
    (k : ℤ) (G_c : Set (M_c.WQ k)) (G_o : Set (M.WQ k))
    (hGc : Submodule.span ℚ G_c = ⊤)
    (hGo : LinearMap.range (restrictWQ res k) ≤ Submodule.span ℚ (restrictWQ res k '' G_o)) :
    Submodule.span ℚ (restrictWQ ι k '' G_c ∪ G_o) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx_res : restrictWQ res k x ∈ Submodule.span ℚ (restrictWQ res k '' G_o) :=
    hGo ⟨x, rfl⟩
  rcases thm_6_5_weight_strictness_lift ι res hexact k G_o hx_res with ⟨z, y, hy, rfl⟩
  have hz_span : z ∈ Submodule.span ℚ G_c := by
    rw [hGc]; exact Submodule.mem_top
  have hιz : restrictWQ ι k z ∈ Submodule.span ℚ (restrictWQ ι k '' G_c) := by
    rw [← Submodule.map_span]
    exact ⟨z, hz_span, rfl⟩
  exact Submodule.add_mem _
    (Submodule.span_mono Set.subset_union_left hιz)
    (Submodule.span_mono Set.subset_union_right hy)

/-- **Theorem 6.5 (Boundary-Weight Strictness Step on `Gr^W_k`):**
The same spanning induction holds verbatim on the pure weight-`k` graded pieces
`Gr^W_k M_c → Gr^W_k M → Gr^W_k M_o`, because `Gr^W_k` preserves exactness by Deligne
strictness (`exact_gradedMap_of_exact`). -/
theorem thm_6_5_boundary_graded_weight_step
    {M_c : MixedHodgeStructure hℚ hℂ} {M : MixedHodgeStructure h'ℚ h'ℂ}
    {M_o : MixedHodgeStructure h''ℚ h''ℂ}
    (ι : M_c.Hom M) (res : M.Hom M_o)
    (hexact : LinearMap.range ι.toRatLinearMap = LinearMap.ker res.toRatLinearMap)
    (k : ℤ)
    (G_c : Set (weightGradedRat M_c.WQ k)) (G_o : Set (weightGradedRat M.WQ k))
    (hGc : Submodule.span ℚ G_c = ⊤)
    (hGo : LinearMap.range (res.gradedMap k) ≤ Submodule.span ℚ (res.gradedMap k '' G_o)) :
    Submodule.span ℚ (ι.gradedMap k '' G_c ∪ G_o) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hres : res.gradedMap k x ∈ Submodule.span ℚ (res.gradedMap k '' G_o) := hGo ⟨x, rfl⟩
  rw [← Submodule.map_span] at hres
  rcases hres with ⟨y, hy, hyx⟩
  have hdiff_ker : x - y ∈ LinearMap.ker (res.gradedMap k) := by
    rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
  rw [← exact_gradedMap_of_exact ι res hexact k] at hdiff_ker
  rcases hdiff_ker with ⟨z, hz⟩
  have hz_span : z ∈ Submodule.span ℚ G_c := by
    rw [hGc]; exact Submodule.mem_top
  have hιz : ι.gradedMap k z ∈ Submodule.span ℚ (ι.gradedMap k '' G_c) := by
    rw [← Submodule.map_span]
    exact ⟨z, hz_span, rfl⟩
  have hx_eq : x = ι.gradedMap k z + y := by
    rw [hz]; abel
  rw [hx_eq]
  exact Submodule.add_mem _
    (Submodule.span_mono Set.subset_union_left hιz)
    (Submodule.span_mono Set.subset_union_right hy)

/-- **Theorem 6.5 (Multi-Stratum Filtration Induction in `MixedHodgeStructureCat`):**
Given a chain of `N + 1` mixed Hodge structures `M 0 → M 1 → ⋯ → M N` (representing the
homology/cohomology of a finite closed stratification `∅ = B_0 ⊂ B_1 ⊂ ⋯ ⊂ B_N = B`) with
open-stratum localization maps `res j : M (j + 1) ⟶ U j` exact at `M (j + 1)`:
if `W_k (M 0) = ⊥` and for each stratum `j < N` a generating family `G j ⊆ W_k (M (j + 1))`
spans the image of `W_k (M (j + 1))` in `W_k (U j)`, then pushing forward `G j` along the
chain into `W_k (M N)` spans all of `W_k (M N)`. -/
def chainHom {N : ℕ} (M : Fin (N + 1) → MixedHodgeStructureCat.{u})
    (ι : ∀ j : Fin N, M j.castSucc ⟶ M j.succ) :
    ∀ (a b : Fin (N + 1)) (_hab : (a : ℕ) ≤ b), M a ⟶ M b
  | a, ⟨b, hb⟩, hab =>
    if h : (a : ℕ) = b then
      eqToHom (by congr 1; exact Fin.ext h)
    else
      have hlt : (a : ℕ) < b := lt_of_le_of_ne hab h
      let j : Fin N := ⟨b - 1, by omega⟩
      chainHom M ι a j.castSucc (by dsimp [j]; omega) ≫
        ι j ≫ eqToHom (by congr 1; ext; dsimp [j]; omega)
termination_by _ b _ => (b : ℕ)

/-- Multi-stratum boundary-weight induction along a finite closed stratification in
`MixedHodgeStructureCat`. -/
theorem thm_6_5_stratum_filtration_induction
    {N : ℕ} (M : Fin (N + 1) → MixedHodgeStructureCat.{u})
    (U : Fin N → MixedHodgeStructureCat.{u})
    (ι : ∀ j : Fin N, M j.castSucc ⟶ M j.succ)
    (res : ∀ j : Fin N, M j.succ ⟶ U j)
    (hexact : ∀ j : Fin N,
      LinearMap.range (ι j).toRatLinearMap = LinearMap.ker (res j).toRatLinearMap)
    (k : ℤ)
    (hbase : (M 0).hs.WQ k = ⊥)
    (G : ∀ j : Fin N, Set ((M j.succ).hs.WQ k))
    (hG : ∀ j : Fin N,
      LinearMap.range (restrictWQ (res j) k) ≤
        Submodule.span ℚ (restrictWQ (res j) k '' G j)) :
    ∀ (m : ℕ) (hm : m ≤ N),
      Submodule.span ℚ
        (⋃ (j : Fin N) (_hj : (j : ℕ) < m),
          restrictWQ (chainHom M ι j.succ ⟨m, by omega⟩ (by dsimp; omega)) k '' G j) =
        (⊤ : Submodule ℚ ((M ⟨m, by omega⟩).hs.WQ k)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [eq_top_iff]
    intro x _
    let v : (M 0).ratCarrier := x.1
    have hxmem : v ∈ (M 0).hs.WQ k := x.2
    rw [hbase, Submodule.mem_bot] at hxmem
    have : x = 0 := Subtype.ext hxmem
    rw [this]
    exact Submodule.zero_mem _
  | succ m ih =>
    intro hm
    let j₀ : Fin N := ⟨m, by omega⟩
    have hm' : m ≤ N := by omega
    have hprev := ih hm'
    have hstep := thm_6_5_boundary_weight_strictness_step (ι j₀) (res j₀) (hexact j₀) k
      (⋃ (j : Fin N) (_hj : (j : ℕ) < m),
        restrictWQ (chainHom M ι j.succ j₀.castSucc (by dsimp [j₀]; omega)) k '' G j)
      (G j₀) hprev (hG j₀)
    rw [eq_top_iff] at hstep ⊢
    intro x _
    have hx := hstep (Submodule.mem_top : x ∈ ⊤)
    refine Submodule.span_mono ?_ hx
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩ | hy
    · rw [Set.mem_iUnion] at hz
      rcases hz with ⟨j, hj⟩
      rw [Set.mem_iUnion] at hj
      rcases hj with ⟨hjm, ⟨w, hw, rfl⟩⟩
      rw [Set.mem_iUnion]
      refine ⟨j, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Nat.lt_succ_of_lt hjm, ⟨w, hw, ?_⟩⟩
      have hchain : chainHom M ι j.succ ⟨m + 1, by omega⟩ (by dsimp; omega) =
          chainHom M ι j.succ j₀.castSucc (by dsimp [j₀]; omega) ≫ ι j₀ := by
        rw [chainHom, dite_eq_right (fun h ↦ by dsimp at h; omega)]
        simp only [eqToHom_refl, Category.comp_id, j₀]
        rfl
      apply Subtype.ext
      change ((chainHom M ι j.succ ⟨m + 1, by omega⟩ (by dsimp; omega)).toRatLinearMap w) =
        (ι j₀).toRatLinearMap ((chainHom M ι j.succ j₀.castSucc (by dsimp [j₀]; omega)).toRatLinearMap w)
      rw [hchain, MixedHodgeStructureCat.comp_toRatLinearMap, LinearMap.comp_apply]
    · rw [Set.mem_iUnion]
      refine ⟨j₀, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Nat.lt_succ_self m, ⟨y, hy, ?_⟩⟩
      have hchain : chainHom M ι j₀.succ ⟨m + 1, by omega⟩ (by dsimp [j₀]; omega) =
          𝟙 (M j₀.succ) := by
        rw [chainHom, dite_eq_left (by rfl)]
        rfl
      apply Subtype.ext
      change (chainHom M ι j₀.succ ⟨m + 1, by omega⟩ (by dsimp [j₀]; omega)).toRatLinearMap
          y.1 = y.1
      rw [hchain, MixedHodgeStructureCat.id_toRatLinearMap, LinearMap.id_apply]

/-- **Theorem 6.5 (Boundary Torus Tate Weight Parity):**
The `i`-th homology of a boundary algebraic torus of complex dimension `e` (`i ≤ 2e`) carries
pure Tate weight `2(2e - i) - 2e`, which equals the lowest possible weight `-i` if and only if
`i = 2e` (the top-degree torus class, where the pure Tate structure `ℚ(e)` is concentrated in
weight `-2e`). -/
theorem thm_6_5_boundary_torus_tate_weight_parity (e i : ℕ) (hi : i ≤ 2 * e) :
    (2 * ((2 * e - i : ℕ) : ℤ) - 2 * (e : ℤ) = -(i : ℤ) ↔ i = 2 * e) ∧
      ((MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap (tate (e : ℤ))).WQ (-(2 * (e : ℤ))) = ⊤ ∧
       (MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap (tate (e : ℤ))).WQ (-(2 * (e : ℤ)) - 1) = ⊥) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [MixedHodgeStructure.ofPure_WQ]
    exact concentratedWeightFiltration_of_le (by omega)
  · rw [MixedHodgeStructure.ofPure_WQ]
    exact concentratedWeightFiltration_of_lt (by omega)

end BoundaryWeightStrictnessInduction

/-! ## Part 3: Theorem 6.5 — Hodge–Riemann Polarization Direct-Sum Splitting -/

section PolarizationSplitting

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n}

/-- Any rational Hodge substructure is preserved by the Weil operator `C`: since `K.WC` is
spanned by its intersections with the Hodge components `H^{p,q}`, and `C` acts as a scalar
on each `H^{p,q}`, `C` maps `K.WC` into itself. -/
theorem weilOperator_mem_WC (K : RationalHodgeSubstructure hℚ hs) {x : Vℂ} (hx : x ∈ K.WC) :
    hs.weilOperator x ∈ K.WC := by
  have hle : K.WC.map hs.weilOperator ≤ K.WC := by
    rw [K.WC_eq_iSup_inf_piece, Submodule.map_iSup]
    refine iSup_le fun p ↦ ?_
    rintro _ ⟨y, ⟨hyK, hyp⟩, rfl⟩
    rw [hs.weilOperator_apply_of_mem hyp]
    exact Submodule.mem_iSup_of_mem p ⟨K.WC.smul_mem _ hyK, (hs.piece p).smul_mem _ hyp⟩
  exact hle ⟨x, hx, rfl⟩

/-- The Hermitian Hodge-metric orthogonal complement of a rational Hodge substructure `K`
(`HodgeForm`, `Metric`) coincides with the polarizing-form orthogonal complement `K^⊥`. -/
theorem hodgeMetric_orthogonal_eq_orthogonal [Module.Finite ℚ Vℚ]
    (P : Polarization hℂ hs) (K : RationalHodgeSubstructure hℚ hs) (v : Vℂ) :
    (∀ w ∈ K.WC, @inner ℂ Vℂ P.hodgeInnerProductCore.toInner v w = 0) ↔
      v ∈ (RationalHodgeSubstructure.orthogonal P K).WC := by
  rw [RationalHodgeSubstructure.orthogonal_WC]
  constructor
  · intro hv w hw
    -- Show `P.Q w v = 0` for all `w ∈ K.WC`.
    -- Since `K.WC` is closed under `latticeConj` and `weilOperator`, any `w ∈ K.WC`
    -- has `w' := (-1)^n • C (conj w) ∈ K.WC` satisfying `C (conj w') = w`.
    have hconj : latticeConj hℂ w ∈ K.WC := by
      simpa only [latticeConjugation_toEquiv_apply] using K.conj_mem_WC hw
    have hCw : hs.weilOperator (latticeConj hℂ w) ∈ K.WC := weilOperator_mem_WC K hconj
    let w' : Vℂ := ((-1 : ℂ) ^ n) • hs.weilOperator (latticeConj hℂ w)
    have hw' : w' ∈ K.WC := K.WC.smul_mem _ hCw
    have hzero := hv w' hw'
    rw [Polarization.hodgeInnerProductCore_inner, ← P.isSymm_hodgeForm.eq] at hzero
    have hinner : P.hodgeForm w' v = 0 := by
      have := congrArg (starRingEnd ℂ) hzero
      simpa only [Complex.conj_conj, map_zero] using this
    rw [P.hodgeForm_apply] at hinner
    have hconj_w' : latticeConj hℂ w' = ((-1 : ℂ) ^ n) • hs.weilOperator w := by
      have hsign : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
        simp [map_zpow₀]
      have hcomm : latticeConj hℂ (hs.weilOperator (latticeConj hℂ w)) = hs.weilOperator w := by
        have hc : latticeConj hℂ (hs.weilOperator (latticeConj hℂ w)) =
            hs.weilOperator (latticeConj hℂ (latticeConj hℂ w)) := by
          simpa only [latticeConjugation_toEquiv_apply] using hs.conj_weilOperator (latticeConj hℂ w)
        rw [hc, latticeConj_apply_apply]
      rw [map_smulₛₗ, hsign, hcomm]
    have hCw' : hs.weilOperator (latticeConj hℂ w') = w := by
      rw [hconj_w', map_smul]
      have hsq : hs.weilOperator (hs.weilOperator w) = ((-1 : ℂ) ^ n) • w := by
        simpa using DFunLike.congr_fun hs.weilOperator_comp_weilOperator w
      rw [hsq, smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have heven : ((-1 : ℂ) ^ (n + n)) = 1 := by
        rw [← two_mul, zpow_mul]
        norm_num
      rw [heven, one_smul]
    rwa [hCw'] at hinner
  · intro hv w hw
    rw [Polarization.hodgeInnerProductCore_inner, P.hodgeForm_eq_conj]
    have hconj : latticeConj hℂ w ∈ K.WC := by
      simpa only [latticeConjugation_toEquiv_apply] using K.conj_mem_WC hw
    have hCv : hs.weilOperator v ∈ (RationalHodgeSubstructure.orthogonal P K).WC :=
      weilOperator_mem_WC (RationalHodgeSubstructure.orthogonal P K) (by
        rwa [RationalHodgeSubstructure.orthogonal_WC])
    rw [RationalHodgeSubstructure.orthogonal_WC] at hCv
    have h0 : P.Q (latticeConj hℂ w) (hs.weilOperator v) = 0 := hCv _ hconj
    have h0' : P.Q (hs.weilOperator v) (latticeConj hℂ w) = 0 := by
      rw [P.Q_symm_weight, h0, mul_zero]
    rw [h0', map_zero]

/-- **Theorem 6.5 (Hodge–Riemann Polarization Direct-Sum Splitting of a Sub-Hodge-Structure):**
For any polarized pure Hodge structure `(hs, P)` on a finite-dimensional rational vector space
and any rational Hodge substructure `K ≤ hs`:
1. `K^⊥ := RationalHodgeSubstructure.orthogonal P K` is a rational Hodge substructure with
   `IsCompl K K^⊥` in the lattice of rational Hodge substructures (and over `ℚ` and `ℂ`).
2. Both `K` and `K^⊥` inherit polarizations via `InducedPolarization`.
3. `K^⊥` is the exact orthogonal complement of `K` for the positive-definite Hermitian Hodge
   metric `P.hodgeInnerProductCore` (`Metric`, `HodgeForm`). -/
theorem thm_6_5_polarized_substructure_splitting [Module.Finite ℚ Vℚ]
    (P : Polarization hℂ hs) (K : RationalHodgeSubstructure hℚ hs) :
    let Kperp := RationalHodgeSubstructure.orthogonal P K
    IsCompl K Kperp ∧
      IsCompl K.WQ Kperp.WQ ∧
      IsCompl K.WC Kperp.WC ∧
      IsPolarization (isBaseChange_integralSubmoduleToComplex hℚ hℂ K.WQ)
        K.hodgeStructure (K.inducedForm P) ∧
      IsPolarization (isBaseChange_integralSubmoduleToComplex hℚ hℂ Kperp.WQ)
        Kperp.hodgeStructure (Kperp.inducedForm P) ∧
      (∀ v : Vℂ, (∀ w ∈ K.WC, @inner ℂ Vℂ P.hodgeInnerProductCore.toInner v w = 0) ↔
        v ∈ Kperp.WC) :=
  ⟨RationalHodgeSubstructure.isCompl_orthogonal P K,
   RationalHodgeSubstructure.isCompl_WQ_orthogonal_WQ P K,
   RationalHodgeSubstructure.isCompl_WC_orthogonal_WC P K,
   K.inducedPolarization_Qint P ▸ (K.inducedPolarization P).isPolarization,
   (RationalHodgeSubstructure.orthogonal P K).inducedPolarization_Qint P ▸
     ((RationalHodgeSubstructure.orthogonal P K).inducedPolarization P).isPolarization,
   hodgeMetric_orthogonal_eq_orthogonal P K⟩

/-- **Categorical Binary Biproduct Splitting `K ⊞ K^⊥ ≅ H` in `PolarizableHodgeStructureCat n`:**
Given a polarized object `X` in `PolarizableHodgeStructureCat n` with polarization `P` and a
rational Hodge substructure `K`, `X` is canonically the categorical biproduct of
`ofSubstructure X K` and `ofSubstructure X K^⊥`. -/
def polarizedBinaryBiproductData {n : ℤ}
    (X : PolarizableHodgeStructureCat.{u} n)
    (P : Polarization X.isBaseChangeComplex X.hs)
    (K : RationalHodgeSubstructure X.isBaseChangeRat X.hs) :
    BinaryBiproductData
      (PolarizableHodgeStructureCat.ofSubstructure X K)
      (PolarizableHodgeStructureCat.ofSubstructure X (RationalHodgeSubstructure.orthogonal P K)) :=
  let Kperp := RationalHodgeSubstructure.orthogonal P K
  have hcompl : IsCompl K Kperp := RationalHodgeSubstructure.isCompl_orthogonal P K
  have hcomplQ : IsCompl K.WQ Kperp.WQ := RationalHodgeSubstructure.isCompl_WQ_orthogonal_WQ P K
  have htotal :
      PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X K Kperp hcompl ≫
          PolarizableHodgeStructureCat.substructureInclusion X K +
        PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X Kperp K hcompl.symm ≫
          PolarizableHodgeStructureCat.substructureInclusion X Kperp = 𝟙 X := by
    apply PolarizableHodgeStructureCat.Hom.ext
    rw [PolarizableHodgeStructureCat.add_toRatLinearMap,
      PolarizableHodgeStructureCat.id_toRatLinearMap,
      PolarizableHodgeStructureCat.substructureRetractionOfIsCompl_comp_substructureInclusion_toRatLinearMap,
      PolarizableHodgeStructureCat.substructureRetractionOfIsCompl_comp_substructureInclusion_toRatLinearMap]
    ext x
    simp only [LinearMap.add_apply, LinearMap.id_apply]
    have hdecomp := Submodule.projection_add_projection_eq_self hcomplQ x
    simpa only [add_comm] using hdecomp
  { bicone :=
      { pt := X
        inl := PolarizableHodgeStructureCat.substructureInclusion X K
        inr := PolarizableHodgeStructureCat.substructureInclusion X Kperp
        fst := PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X K Kperp hcompl
        snd := PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X Kperp K hcompl.symm
        inl_fst :=
          PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl
            X K Kperp hcompl
        inl_snd :=
          PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl_eq_zero
            X Kperp K hcompl.symm le_rfl
        inr_fst :=
          PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl_eq_zero
            X K Kperp hcompl le_rfl
        inr_snd :=
          PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl
            X Kperp K hcompl.symm }
    isBilimit := isBinaryBilimitOfTotal _ htotal }

/-- **Canonical Categorical Splitting Isomorphism `K ⊞ K^⊥ ≅ X` in `PolarizableHodgeStructureCat n`:**
Every polarized sub-Hodge-structure `K ≤ X` splits off canonically as a categorical direct
summand `ofSubstructure X K ⊞ ofSubstructure X K^⊥ ≅ X`. -/
def polarizedDirectSumIso {n : ℤ}
    (X : PolarizableHodgeStructureCat.{u} n)
    (P : Polarization X.isBaseChangeComplex X.hs)
    (K : RationalHodgeSubstructure X.isBaseChangeRat X.hs) :
    PolarizableHodgeStructureCat.ofSubstructure X K ⊞
      PolarizableHodgeStructureCat.ofSubstructure X
        (RationalHodgeSubstructure.orthogonal P K) ≅ X :=
  let Kperp := RationalHodgeSubstructure.orthogonal P K
  have hcompl : IsCompl K Kperp := RationalHodgeSubstructure.isCompl_orthogonal P K
  have hcomplQ : IsCompl K.WQ Kperp.WQ := RationalHodgeSubstructure.isCompl_WQ_orthogonal_WQ P K
  { hom := biprod.desc
      (PolarizableHodgeStructureCat.substructureInclusion X K)
      (PolarizableHodgeStructureCat.substructureInclusion X Kperp)
    inv := biprod.lift
      (PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X K Kperp hcompl)
      (PolarizableHodgeStructureCat.substructureRetractionOfIsCompl X Kperp K hcompl.symm)
    hom_inv_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl]
        · simp [PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl_eq_zero]
      · apply biprod.hom_ext
        · simp [PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl_eq_zero]
        · simp [PolarizableHodgeStructureCat.substructureInclusion_comp_substructureRetractionOfIsCompl]
          rfl
    inv_hom_id := by
      rw [biprod.lift_desc]
      apply PolarizableHodgeStructureCat.Hom.ext
      rw [PolarizableHodgeStructureCat.add_toRatLinearMap,
        PolarizableHodgeStructureCat.id_toRatLinearMap,
        PolarizableHodgeStructureCat.substructureRetractionOfIsCompl_comp_substructureInclusion_toRatLinearMap,
        PolarizableHodgeStructureCat.substructureRetractionOfIsCompl_comp_substructureInclusion_toRatLinearMap]
      ext x
      simp only [LinearMap.add_apply, LinearMap.id_apply]
      have hdecomp := Submodule.projection_add_projection_eq_self hcomplQ x
      simpa only [add_comm] using hdecomp }

/-- **Theorem 6.5 (Polarization Direct-Sum Splitting of a Morphism Kernel in Hodge Theory):**
For any morphism `f : X ⟶ Y` in `PolarizableHodgeStructureCat n` with a polarization `P` on `X`,
the rational kernel `K := ker f` is a `RationalHodgeSubstructure` of `X` whose orthogonal
complement `K^⊥` satisfies:
1. `IsCompl K K^⊥` (in `RationalHodgeSubstructure`, over `ℚ`, and over `ℂ`),
2. `K ⊞ K^⊥ ≅ X` in `PolarizableHodgeStructureCat n` (and in `MixedHodgeStructureCat` via
   `PolarizableHodgeStructureCat.mixed`),
3. `f` restricted to `K^⊥` is injective on rational vectors and has the same rational image as
   `f` (splitting the exact sequence `0 → K → X → im f → 0` in the category of Hodge structures). -/
theorem thm_6_5_boundary_kernel_polarization_splitting {n : ℤ}
    {X Y : PolarizableHodgeStructureCat.{u} n}
    (P : Polarization X.isBaseChangeComplex X.hs)
    (f : X ⟶ Y) :
    let K : RationalHodgeSubstructure X.isBaseChangeRat X.hs :=
      RationalHodgeSubstructure.ofRationalMorphismKer
        (f.hom.toLinearMap_def ▸ PolarizableHodgeStructureCat.Hom.isMorphism f)
    let Kperp := RationalHodgeSubstructure.orthogonal P K
    IsCompl K Kperp ∧
      Nonempty (PolarizableHodgeStructureCat.ofSubstructure X K ⊞
        PolarizableHodgeStructureCat.ofSubstructure X Kperp ≅ X) ∧
      Nonempty ((PolarizableHodgeStructureCat.mixed.obj
          (PolarizableHodgeStructureCat.ofSubstructure X K ⊞
            PolarizableHodgeStructureCat.ofSubstructure X Kperp)) ≅
        PolarizableHodgeStructureCat.mixed.obj X) ∧
      Function.Injective (PolarizableHodgeStructureCat.substructureInclusion X Kperp ≫ f).hom.toRatLinearMap ∧
      LinearMap.range (PolarizableHodgeStructureCat.substructureInclusion X Kperp ≫ f).hom.toRatLinearMap =
        LinearMap.range f.hom.toRatLinearMap := by
  intro K Kperp
  have hcompl : IsCompl K Kperp := RationalHodgeSubstructure.isCompl_orthogonal P K
  have hcomplQ : IsCompl K.WQ Kperp.WQ := RationalHodgeSubstructure.isCompl_WQ_orthogonal_WQ P K
  have hiso := polarizedDirectSumIso X P K
  have hKWQ : K.WQ = LinearMap.ker f.hom.toRatLinearMap :=
    RationalHodgeSubstructure.ofRationalMorphismKer_WQ _
  have hcomp : (PolarizableHodgeStructureCat.substructureInclusion X Kperp ≫ f).hom.toRatLinearMap =
      f.hom.toRatLinearMap.comp (PolarizableHodgeStructureCat.substructureInclusion X Kperp).hom.toRatLinearMap :=
    PolarizableHodgeStructureCat.comp_toRatLinearMap _ f
  have hincl : (PolarizableHodgeStructureCat.substructureInclusion X Kperp).hom.toRatLinearMap =
      Kperp.WQ.subtype :=
    PolarizableHodgeStructureCat.substructureInclusion_toRatLinearMap X Kperp
  refine ⟨hcompl, ⟨hiso⟩, ⟨PolarizableHodgeStructureCat.mixed.mapIso hiso⟩, ?_, ?_⟩
  · rw [hcomp, hincl]
    intro x y hxy
    have hx : (Kperp.WQ.subtype x : X.ratCarrier) ∈ Kperp.WQ := x.2
    have hy : (Kperp.WQ.subtype y : X.ratCarrier) ∈ Kperp.WQ := y.2
    have hdiff_ker : Kperp.WQ.subtype x - Kperp.WQ.subtype y ∈ LinearMap.ker f.hom.toRatLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    have hdiff_K : Kperp.WQ.subtype x - Kperp.WQ.subtype y ∈ K.WQ := by
      rwa [hKWQ]
    have hzero : Kperp.WQ.subtype x - Kperp.WQ.subtype y = 0 :=
      Submodule.disjoint_def.mp hcomplQ.disjoint _ hdiff_K (Kperp.WQ.sub_mem hx hy)
    exact Submodule.subtype_injective Kperp.WQ (sub_eq_zero.mp hzero)
  · rw [hcomp, hincl]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨Kperp.WQ.subtype x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have htop : x ∈ K.WQ ⊔ Kperp.WQ := by
        rw [hcomplQ.sup_eq_top]
        exact Submodule.mem_top
      rw [Submodule.mem_sup] at htop
      rcases htop with ⟨u, hu, v, hv, rfl⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      have hu0 : f.hom.toRatLinearMap u = 0 := by
        rw [hKWQ, LinearMap.mem_ker] at hu
        exact hu
      simp only [LinearMap.comp_apply, map_add, hu0, zero_add]
      rfl

end PolarizationSplitting

end NonPeriodsDeep
