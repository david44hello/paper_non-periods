-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Monodromy, descent of the Hodge span and cohomological splittings

These are the representation-theoretic and linear-algebraic steps of Theorems
5.3 and 6.5, Lemma 6.1 and Proposition 2.1. In particular the splitting
argument for a moved line makes no semisimplicity assumption.
-/

@[expose] public section

noncomputable section

namespace NonPeriods

open Module TensorProduct

/-! ## Theorem 5.3, Step A. The two lines -/

section Lines

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Translation in the projective action, expressed by the image submodule. -/
def translateLine (ρ : Representation K G V) (g : G) (L : Submodule K V) :=
  L.map (ρ g)

variable (ρ : Representation K G V)

@[simp] lemma translateLine_one (L : Submodule K V) : translateLine ρ 1 L = L := by
  simp [translateLine, Module.End.one_eq_id]

lemma translateLine_mul (g h : G) (L : Submodule K V) :
    translateLine ρ (g * h) L = translateLine ρ g (translateLine ρ h L) := by
  rw [translateLine, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
  rfl

lemma translateLine_injective (g : G) : Function.Injective (translateLine ρ g) := by
  intro L M h
  simpa only [← translateLine_mul, inv_mul_cancel, translateLine_one] using
    congrArg (translateLine ρ g⁻¹) h

lemma translateLine_finrank (g : G) (L : Submodule K V) :
    finrank K (translateLine ρ g L) = finrank K L := by
  have hi : Function.Injective (ρ g) := by
    have hi : Function.LeftInverse (ρ g⁻¹) (ρ g) := by
      intro x
      change (ρ g⁻¹ * ρ g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact hi.injective
  exact (Submodule.equivMapOfInjective (ρ g) hi L).finrank_eq.symm

/-- Stabilizer in the acting group, without any choice of basis. -/
def lineStabilizer (L : Submodule K V) : Subgroup G where
  carrier := {g | translateLine ρ g L = L}
  one_mem' := translateLine_one ρ L
  mul_mem' {g h} hg hh := by
    change translateLine ρ (g * h) L = L
    rw [translateLine_mul, show translateLine ρ h L = L from hh]
    exact hg
  inv_mem' {g} hg := by
    apply translateLine_injective ρ g
    rw [← translateLine_mul, mul_inv_cancel, translateLine_one]
    exact Eq.symm hg

private lemma lines_disjoint {L M : Submodule K V}
    (hl : finrank K L = 1) (hm : finrank K M = 1) (hne : L ≠ M) :
    L ⊓ M = ⊥ := by
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  let : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by omega)
  have hlt : L ⊓ M < L := lt_of_le_of_ne inf_le_left fun he =>
    hne (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp he) (hl.trans hm.symm))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- The splitting itself needs only one moved line in dimension two. -/
theorem moved_line_isCompl (hv : finrank K V = 2) (L : Submodule K V)
    (hl : finrank K L = 1) (γ : G) (hmoved : translateLine ρ γ L ≠ L) :
    IsCompl L (translateLine ρ γ L) := by
  let : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have hm := (translateLine_finrank ρ γ L).trans hl
  have hd := lines_disjoint hl hm (Ne.symm hmoved)
  refine IsCompl.of_eq hd (Submodule.eq_top_of_finrank_eq ?_)
  have h := Submodule.finrank_sup_add_finrank_inf_eq L (translateLine ρ γ L)
  rw [Submodule.finrank_eq_zero.mpr hd, add_zero, hl, hm] at h
  exact h.trans hv.symm

/-- Normality transports invariance of a line to all its translates. -/
theorem translateLine_invariant (N : Subgroup G) [hn : N.Normal] (L : Submodule K V)
    (hinv : N ≤ lineStabilizer ρ L) (g : G) :
    N ≤ lineStabilizer ρ (translateLine ρ g L) := by
  intro n h
  have hg : translateLine ρ (g⁻¹ * n * g) L = L := hinv (hn.conj_mem' n h g)
  change translateLine ρ n (translateLine ρ g L) = _
  rw [← translateLine_mul, show n * g = g * (g⁻¹ * n * g) by group, translateLine_mul, hg]

private lemma trace_off_diagonal {L M : Submodule K V} (hc : IsCompl L M)
    (T : Module.End K V) (h : L.map T ≤ M) :
    LinearMap.trace K V (T * L.projection M hc) = 0 := by
  let P := L.projection M hc
  have hp : P * P = P := Submodule.isIdempotentElem_projection hc
  have hz : P * (T * P) = 0 := by
    ext x
    exact (Submodule.projection_apply_eq_zero_iff hc).mpr
      (h (Submodule.mem_map_of_mem (Submodule.projection_apply_mem hc x)))
  change LinearMap.trace K V (T * P) = 0
  calc
    _ = LinearMap.trace K V ((T * P) * P) := by rw [mul_assoc, hp]
    _ = 0 := by rw [LinearMap.trace_mul_comm, hz, map_zero]

private lemma trace_swap {L M : Submodule K V} (hc : IsCompl L M)
    (T : Module.End K V) (h : L.map T = M) (h' : M.map T = L) :
    LinearMap.trace K V T = 0 := by
  have hh : L.projection M hc + M.projection L hc.symm = 1 :=
    Submodule.projection_add_projection_eq_id hc
  have hs := congrArg (fun A => LinearMap.trace K V (T * A)) hh
  simpa only [mul_one, mul_add, map_add, trace_off_diagonal hc T h.le,
    trace_off_diagonal hc.symm T h'.le, zero_add] using hs.symm

private lemma index_two_character (H : Subgroup G) (hi : H.index = 2)
    (hne : (-1 : K) ≠ 1) :
    ∃ η : G →* Kˣ, η.ker = H ∧ ∀ g, (η g : K) ^ 2 = 1 := by
  classical
  let f : G →* K :=
    { toFun := fun g => if g ∈ H then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Subgroup.mul_mem_iff_of_index_two hi]
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb] }
  refine ⟨f.toHomUnits, ?_, ?_⟩
  · ext g
    rw [MonoidHom.mem_ker, Units.ext_iff, MonoidHom.coe_toHomUnits]
    change (if g ∈ H then (1 : K) else -1) = 1 ↔ _
    by_cases hg : g ∈ H <;> simp [hg, hne]
  · intro g
    rw [MonoidHom.coe_toHomUnits]
    change (if g ∈ H then (1 : K) else -1) ^ 2 = 1
    split <;> simp

/-- Theorem 5.3, Step A. If only two invariant lines occur, the stabilizer
has index two and the trace vanishes on its other coset. Only the faithful
sign character requires characteristic different from two. -/
theorem thm_5_3_stepA_index2_induced_dichotomy (hv : finrank K V = 2)
    (N : Subgroup G) [N.Normal] (L : Submodule K V) (hl : finrank K L = 1)
    (hinv : N ≤ lineStabilizer ρ L) (γ : G) (hmoved : translateLine ρ γ L ≠ L)
    (htwo : ∀ U : Submodule K V, finrank K U = 1 → N ≤ lineStabilizer ρ U →
      U = L ∨ U = translateLine ρ γ L) :
    IsCompl L (translateLine ρ γ L) ∧
    (lineStabilizer ρ L).index = 2 ∧
    (∀ g ∉ lineStabilizer ρ L, LinearMap.trace K V (ρ g) = 0) ∧
    ((-1 : K) ≠ 1 → ∃ η : G →* Kˣ, η.ker = lineStabilizer ρ L ∧
      (∀ g, (η g : K) ^ 2 = 1) ∧
      ∀ g, LinearMap.trace K V (ρ g) = (η g : K) * LinearMap.trace K V (ρ g)) := by
  have hc := moved_line_isCompl ρ hv L hl γ hmoved
  have horbit (g : G) := htwo _ ((translateLine_finrank ρ g L).trans hl)
    (translateLine_invariant ρ N L hinv g)
  have hswap (g : G) (hg : g ∉ lineStabilizer ρ L) :
      translateLine ρ g L = translateLine ρ γ L ∧
      translateLine ρ g (translateLine ρ γ L) = L := by
    have h₁ := (horbit g).resolve_left hg
    refine ⟨h₁, ?_⟩
    rw [← translateLine_mul]
    apply (horbit (g * γ)).resolve_right
    rw [translateLine_mul]
    exact fun h => hmoved (translateLine_injective ρ g (h.trans h₁.symm))
  have hi : (lineStabilizer ρ L).index = 2 := by
    refine Subgroup.index_eq_two_iff.mpr ⟨γ, fun g => ?_⟩
    rw [xor_iff_or_and_not_and]
    change (translateLine ρ (g * γ) L = L ∨ translateLine ρ g L = L) ∧
      ¬(translateLine ρ (g * γ) L = L ∧ translateLine ρ g L = L)
    rw [translateLine_mul]
    exact ⟨or_iff_not_imp_right.mpr (fun hg => (hswap g hg).2),
      fun ⟨h, h'⟩ => hmoved (translateLine_injective ρ g (h.trans h'.symm))⟩
  have hz (g : G) (hg : g ∉ lineStabilizer ρ L) :=
    trace_swap hc (ρ g) (hswap g hg).1 (hswap g hg).2
  refine ⟨hc, hi, hz, fun hne => ?_⟩
  obtain ⟨η, hk, hs⟩ := index_two_character _ hi hne
  refine ⟨η, hk, hs, fun g => ?_⟩
  by_cases hg : g ∈ lineStabilizer ρ L
  · have he : η g = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ hg)
    simp [he]
  · rw [hz g hg, mul_zero]

/-- Distinct eigenvalues on complementary lines force every invariant
line to be one of the two. A single separating group element suffices. -/
theorem two_lines_of_separating_element (N : Subgroup G)
    {L M : Submodule K V} (hl : finrank K L = 1) (hm : finrank K M = 1)
    (hc : IsCompl L M) (n : N) (a b : K) (hab : a ≠ b)
    (ha : ∀ x ∈ L, ρ n x = a • x) (hb : ∀ x ∈ M, ρ n x = b • x)
    (U : Submodule K V) (hu : finrank K U = 1) (hinv : N ≤ lineStabilizer ρ U) :
    U = L ∨ U = M := by
  by_contra! hne
  have h₁ := lines_disjoint hu hl hne.1
  have h₂ := lines_disjoint hu hm hne.2
  have hz : U = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨l, hL, m, hM, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ L ⊔ M by rw [hc.sup_eq_top]; trivial)
    have hmem : ρ n (l + m) ∈ U := by
      have he : translateLine ρ n U = U := hinv n.property
      exact he ▸ (show ρ n (l + m) ∈ translateLine ρ n U from Submodule.mem_map_of_mem hx)
    have hd : (a - b) • l ∈ U := by
      have h := U.sub_mem hmem (U.smul_mem b hx)
      rwa [map_add, ha l hL, hb m hM, smul_add, add_sub_add_right_eq_sub, ← sub_smul] at h
    have hlz : (a - b) • l = 0 := by
      have h : (a - b) • l ∈ U ⊓ L := ⟨hd, L.smul_mem _ hL⟩
      rw [h₁] at h
      exact h
    have hl0 := (smul_eq_zero.mp hlz).resolve_left (sub_ne_zero.mpr hab)
    rw [hl0, zero_add] at hx ⊢
    rw [← h₂]
    exact ⟨hx, hM⟩
  let : FiniteDimensional K U := FiniteDimensional.of_finrank_pos (by omega)
  have := Submodule.finrank_eq_zero.mpr hz
  omega

/-- In the character case, the conjugate character differs at some element.
This supplies both movement and the two-line hypothesis of Step A. -/
theorem moved_character_two_lines (hv : finrank K V = 2)
    (N : Subgroup G) [hn : N.Normal] (L : Submodule K V) (hl : finrank K L = 1)
    (χ : N →* Kˣ) (hχ : ∀ n : N, ∀ x ∈ L, ρ n x = (χ n : K) • x)
    (γ : G) (n : N)
    (hm : χ n ≠ χ ⟨γ⁻¹ * n.val * γ, hn.conj_mem' n n.property γ⟩) :
    translateLine ρ γ L ≠ L ∧
      ∀ U : Submodule K V, finrank K U = 1 → N ≤ lineStabilizer ρ U →
        U = L ∨ U = translateLine ρ γ L := by
  let n' : N := ⟨γ⁻¹ * n.val * γ, hn.conj_mem' n n.property γ⟩
  have hne : (χ n : K) ≠ (χ n' : K) := fun h => hm (Units.ext h)
  have hb : ∀ y ∈ translateLine ρ γ L, ρ n y = (χ n' : K) • y := by
    rintro _ ⟨x, hx, rfl⟩
    change (ρ n.val * ρ γ) x = _
    rw [← map_mul, show n.val * γ = γ * n'.val by dsimp [n']; group, map_mul,
      Module.End.mul_apply, hχ n' x hx, map_smul]
  have moved : translateLine ρ γ L ≠ L := by
    intro he
    rw [he] at hb
    have hz : L = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have h : ((χ n : K) - (χ n' : K)) • x = 0 := by
        rw [sub_smul, ← hχ n x hx, hb x hx, sub_self]
      exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
    have := Submodule.finrank_eq_zero.mpr hz
    omega
  exact ⟨moved, two_lines_of_separating_element ρ N hl ((translateLine_finrank ρ γ L).trans hl)
    (moved_line_isCompl ρ hv L hl γ moved) n _ _ hne (hχ n) hb⟩

/-- Step A from the character hypothesis alone. The same restricted
character gives invariance, and its movement gives the two distinct lines. -/
theorem thm_5_3_stepA_of_moved_character (hv : finrank K V = 2)
    (N : Subgroup G) [hn : N.Normal] (L : Submodule K V) (hl : finrank K L = 1)
    (χ : N →* Kˣ) (hχ : ∀ n : N, ∀ x ∈ L, ρ n x = (χ n : K) • x)
    (γ : G) (n : N)
    (hm : χ n ≠ χ ⟨γ⁻¹ * n.val * γ, hn.conj_mem' n n.property γ⟩)
    (hne : (-1 : K) ≠ 1) :
    IsCompl L (translateLine ρ γ L) ∧
    (lineStabilizer ρ L).index = 2 ∧
    (∀ g ∉ lineStabilizer ρ L, LinearMap.trace K V (ρ g) = 0) ∧
    ∃ η : G →* Kˣ, η.ker = lineStabilizer ρ L ∧
      (∀ g, (η g : K) ^ 2 = 1) ∧
      ∀ g, LinearMap.trace K V (ρ g) = (η g : K) * LinearMap.trace K V (ρ g) := by
  have hinv : N ≤ lineStabilizer ρ L := by
    intro g hg
    change translateLine ρ g L = L
    let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
    apply Submodule.eq_of_le_of_finrank_eq _ (translateLine_finrank ρ g L)
    rintro _ ⟨x, hx, rfl⟩
    rw [show ρ g x = (χ ⟨g, hg⟩ : K) • x from hχ ⟨g, hg⟩ x hx]
    exact L.smul_mem _ hx
  obtain ⟨hmoved, htwo⟩ := moved_character_two_lines ρ hv N L hl χ hχ γ n hm
  obtain ⟨hc, hi, hz, he⟩ :=
    thm_5_3_stepA_index2_induced_dichotomy ρ hv N L hl hinv γ hmoved htwo
  exact ⟨hc, hi, hz, he hne⟩

end Lines

/-! ## Theorem 5.3, Step B. Schur's lemma and the twist -/

section Schur

open Representation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The one-dimensional representation on the scalar field. -/
def characterLine (χ : G →* Kˣ) : Representation K G K where
  toFun g := (χ g : K) • (1 : Module.End K K)
  map_one' := by simp
  map_mul' g h := by ext; simp [mul_comm]

private def postcomposeIso {A : Representation K G V} {B : Representation K G W}
    (e : A.Equiv B) : A.IntertwiningMap A ≃ₗ[K] A.IntertwiningMap B :=
  LinearEquiv.ofLinearMap (IntertwiningMap.llcomp A A B e.toIntertwiningMap)
    (IntertwiningMap.llcomp A B A e.symm.toIntertwiningMap)
    (by
      apply LinearMap.ext
      intro f
      apply IntertwiningMap.ext
      exact LinearMap.ext fun x => e.apply_symm_apply (f x))
    (by
      apply LinearMap.ext
      intro f
      apply IntertwiningMap.ext
      exact LinearMap.ext fun x => e.symm_apply_apply (f x))

private def scalarIso [IsAlgClosed K] [FiniteDimensional K V]
    {A : Representation K G V} {B : Representation K G W} [A.IsIrreducible]
    (e : A.Equiv B) : K ≃ₗ[K] A.IntertwiningMap B :=
  (LinearEquiv.ofBijective (Algebra.linearMap K (A.IntertwiningMap A))
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed).trans (postcomposeIso e)

private lemma scalarIso_apply [IsAlgClosed K] [FiniteDimensional K V]
    {A : Representation K G V} {B : Representation K G W} [A.IsIrreducible]
    (e : A.Equiv B) (a : K) : (scalarIso e a).toLinearMap = a • e.toLinearMap := by
  apply LinearMap.ext
  intro x
  exact map_smul e.toLinearMap a x

variable (ρ : Representation K G V) (σ : Representation K G W) (N : Subgroup G)

/-- Restriction of a representation to a subgroup. -/
abbrev restrictTo : Representation K N V := ρ.comp N.subtype

private lemma conjugate_intertwines [hn : N.Normal]
    (e : (restrictTo ρ N).Equiv (restrictTo σ N)) (g : G) (n : N) (v : V) :
    linHom ρ σ g e.toLinearMap (restrictTo ρ N n v) =
      restrictTo σ N n (linHom ρ σ g e.toLinearMap v) := by
  let m : N := ⟨g⁻¹ * n.val * g, hn.conj_mem' n n.property g⟩
  have h₁ : ρ g⁻¹ * ρ n.val = ρ m.val * ρ g⁻¹ := by
    rw [← map_mul, ← map_mul]
    simp [m, mul_assoc]
  have h₂ : σ g * σ m.val = σ n.val * σ g := by
    rw [← map_mul, ← map_mul]
    simp [m, ← mul_assoc]
  have he : ∀ x, e.toLinearMap (ρ m.val x) = σ m.val (e.toLinearMap x) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap m
  change σ g (e.toLinearMap ((ρ g⁻¹ * ρ n.val) v)) = σ n.val (σ g (e.toLinearMap (ρ g⁻¹ v)))
  rw [h₁, Module.End.mul_apply, he]
  exact DFunLike.congr_fun h₂ _

private lemma twist_equiv (χ : G →* Kˣ) (e : V ≃ₗ[K] W)
    (he : ∀ g, linHom ρ σ g e.toLinearMap = (χ g : K) • e.toLinearMap) :
    Nonempty ((ρ.tprod (characterLine χ)).Equiv σ) := by
  refine ⟨Representation.Equiv.mk ((TensorProduct.rid K V).trans e) ?_⟩
  intro g
  have h (v : V) : σ g (e v) = (χ g : K) • e (ρ g v) := by
    have hx := DFunLike.congr_fun (he g) (ρ g v)
    change σ g (e ((ρ g⁻¹ * ρ g) v)) = _ at hx
    rw [← map_mul, inv_mul_cancel, map_one] at hx
    exact hx
  ext v
  simp [characterLine, h]

/-- Theorem 5.3, Step B. Normality makes the intertwiner line stable.
The character acts on the whole line and its exponent divides the index
when that index is finite. The isomorphism uses the actual tensor product. -/
theorem thm_5_3_stepB_schur_character_extraction [N.Normal] [IsAlgClosed K]
    [FiniteDimensional K V] [(restrictTo ρ N).IsIrreducible]
    (e : (restrictTo ρ N).Equiv (restrictTo σ N)) :
    finrank K ((restrictTo ρ N).IntertwiningMap (restrictTo σ N)) = 1 ∧
    ∃ χ : G →* Kˣ, N ≤ χ.ker ∧
      (∀ g, χ g ^ N.index = 1) ∧
      (∀ (g : G) (f : (restrictTo ρ N).IntertwiningMap (restrictTo σ N)),
        linHom ρ σ g f.toLinearMap = (χ g : K) • f.toLinearMap) ∧
      Nonempty ((ρ.tprod (characterLine χ)).Equiv σ) := by
  let E := scalarIso e
  refine ⟨E.finrank_eq.symm.trans (CommSemiring.finrank_self K), ?_⟩
  let F := e.toLinearMap
  let C := linHom ρ σ
  let cg (g : G) := (C g F).intertwiningMap_of_isIntertwiningMap
    (restrictTo ρ N) (restrictTo σ N) (conjugate_intertwines ρ σ N e g)
  let a (g : G) := E.symm (cg g)
  have hscale (g : G) : C g F = a g • F := by
    have h : E (a g) = cg g := E.apply_symm_apply _
    exact (congrArg IntertwiningMap.toLinearMap h).symm.trans (scalarIso_apply e (a g))
  have unique (x y : K) (h : x • F = y • F) : x = y := by
    apply E.injective
    apply IntertwiningMap.ext
    exact (scalarIso_apply e x).trans (h.trans (scalarIso_apply e y).symm)
  let z : G →* K :=
    { toFun := a
      map_one' := unique _ _ (by rw [← hscale, map_one, one_smul]; rfl)
      map_mul' := fun g h => unique _ _ (by
        rw [← hscale, map_mul, Module.End.mul_apply, hscale, map_smul, hscale,
          smul_smul, mul_comm]) }
  let χ := z.toHomUnits
  have hn : N ≤ χ.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change a n = 1
    apply unique
    rw [← hscale, one_smul]
    ext v
    have hi : F (ρ n⁻¹ v) = σ n⁻¹ (F v) :=
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap ⟨n⁻¹, N.inv_mem hn⟩ v
    change σ n (F (ρ n⁻¹ v)) = F v
    rw [hi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨χ, hn, fun g => ?_, ?_, twist_equiv ρ σ χ e.toLinearEquiv hscale⟩
  · rw [← map_pow]
    exact MonoidHom.mem_ker.mp (hn (N.pow_index_mem g))
  · intro g f
    obtain ⟨x, rfl⟩ := E.surjective f
    change C g (scalarIso e x).toLinearMap = a g • (scalarIso e x).toLinearMap
    rw [scalarIso_apply, map_smul]
    exact (congrArg (fun t => x • t) (hscale g)).trans (smul_comm _ _ _)

end Schur

/-! ## Lemma 6.1. Descent of the orbit span -/

section Descent

open scoped ComplexConjugate

variable {T : Type*} [AddCommGroup T] [Module ℚ T]

/-- Complex conjugation on the scalar factor of the Betti complexification. -/
def bettiConj : (ℂ ⊗[ℚ] T) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] T) where
  toFun := TensorProduct.map (Complex.conjAe.toLinearEquiv.restrictScalars ℚ).toLinearMap
    (LinearMap.id : T →ₗ[ℚ] T)
  map_add' := map_add _
  map_smul' z x := by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add, map_add, hu, hv]
    | tmul a t =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul']
      change conj (z * a) ⊗ₜ[ℚ] t = (conj z * conj a) ⊗ₜ[ℚ] t
      rw [map_mul]

@[simp] theorem bettiConj_tmul (z : ℂ) (x : T) :
    bettiConj (z ⊗ₜ[ℚ] x) = conj z ⊗ₜ[ℚ] x := rfl

@[simp] theorem bettiConj_involutive (x : ℂ ⊗[ℚ] T) :
    bettiConj (bettiConj x) = x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul a t => simp

/-- A rational subspace contained after comparison in the Hodge filtration
lies also in its conjugate. Here the filtration is pulled back to Betti coordinates. -/
theorem hodge_conjugation (W : Submodule ℚ T) (F : Submodule ℂ (ℂ ⊗[ℚ] T))
    (h : W.baseChange ℂ ≤ F) :
    W.baseChange ℂ ≤ F ⊓ F.map bettiConj := by
  refine le_inf h ?_
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨1 ⊗ₜ[ℚ] x, h (Submodule.tmul_mem_baseChange_of_mem 1 hx), by simp⟩

theorem betti_scalar_extension :
    IsBaseChange ℂ (TensorProduct.mk ℚ ℂ T 1) :=
  IsBaseChange.of_equiv (LinearEquiv.refl ℂ _) (fun _ => rfl)

variable [FiniteDimensional ℚ T]

/-- The canonical identification of the extended dual with the complex dual. -/
def bettiDual : (ℂ ⊗[ℚ] Dual ℚ T) ≃ₗ[ℂ] Dual ℂ (ℂ ⊗[ℚ] T) :=
  (betti_scalar_extension (T := T)).toDualBaseChange

theorem bettiDual_tmul (a : ℂ) (f : Dual ℚ T) (t : T) :
    bettiDual (a ⊗ₜ[ℚ] f) (1 ⊗ₜ[ℚ] t) = a * algebraMap ℚ ℂ (f t) :=
  (betti_scalar_extension (T := T)).toDualBaseChange_tmul a f t

omit [FiniteDimensional ℚ T] in
private theorem finrank_complexification (W : Submodule ℚ T) :
    finrank ℂ (W.baseChange ℂ) = finrank ℚ W := by
  rw [← (Submodule.toBaseChange.toLinearEquiv ℂ W).finrank_eq, Module.finrank_baseChange]

private theorem dual_annihilator_descends (P : Submodule ℚ (Dual ℚ T)) :
    (P.dualCoannihilator.baseChange ℂ).dualAnnihilator =
      (P.baseChange ℂ).map bettiDual.toLinearMap := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    let φ := bettiDual (1 ⊗ₜ[ℚ] f)
    suffices h : P.dualCoannihilator.baseChange ℂ ≤ LinearMap.ker φ from fun x hx => h hx
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    change bettiDual (1 ⊗ₜ[ℚ] f) (1 ⊗ₜ[ℚ] t) = 0
    rw [bettiDual_tmul, (Submodule.mem_dualCoannihilator t).mp ht f hf, map_zero, mul_zero]
  · have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq P
    have he := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (P.dualCoannihilator.baseChange ℂ)
    rw [finrank_complexification, Module.finrank_baseChange] at he
    rw [← (Submodule.equivMapOfInjective bettiDual.toLinearMap bettiDual.injective
      (P.baseChange ℂ)).finrank_eq, finrank_complexification]
    omega

variable {R ι : Type*} [AddCommGroup R] [Module ℚ R]

/-- Pointwise evaluation on a family of complex points of the rational orbit.
The hypotheses say that complex points separate scalar-extended functions
and that evaluation agrees with the indicated orbit on rational linear forms. -/
theorem orbit_span_annihilator (ev : Dual ℚ T →ₗ[ℚ] R)
    (orbit : ι → ℂ ⊗[ℚ] T) (points : ι → Dual ℂ (ℂ ⊗[ℚ] R))
    (separates : ∀ y, (∀ i, points i y = 0) → y = 0)
    (agrees : ∀ i f, points i (1 ⊗ₜ[ℚ] ev f) = bettiDual (1 ⊗ₜ[ℚ] f) (orbit i)) :
    (Submodule.span ℂ (Set.range orbit)).dualAnnihilator =
      (ev.ker.baseChange ℂ).map bettiDual.toLinearMap := by
  have hbase : LinearMap.ker (ev.baseChange ℂ) = ev.ker.baseChange ℂ :=
    Module.Flat.ker_lTensor_eq ℂ ℂ ev
  have h (i : ι) (x : ℂ ⊗[ℚ] Dual ℚ T) :
      points i (ev.baseChange ℂ x) = bettiDual x (orbit i) := by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp [hu, hv]
    | tmul a f =>
      have hx : a ⊗ₜ[ℚ] f = a • (1 ⊗ₜ[ℚ] f) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hx, map_smul, map_smul, LinearMap.baseChange_tmul, agrees, map_smul,
        LinearMap.smul_apply]
  rw [← hbase]
  apply le_antisymm
  · intro φ hφ
    obtain ⟨x, rfl⟩ := bettiDual.surjective φ
    refine ⟨x, LinearMap.mem_ker.mpr (separates _ fun i => ?_), rfl⟩
    rw [h]
    exact (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    suffices hh : Submodule.span ℂ (Set.range orbit) ≤ LinearMap.ker (bettiDual x)
        from fun v hv => hh hv
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change bettiDual x (orbit i) = 0
    rw [← h, LinearMap.mem_ker.mp hx, map_zero]

/-- Lemma 6.1. The rational subspace is explicitly the coannihilator of
the evaluation kernel. Applying the filtration test on generators suffices. -/
theorem lemma_6_1_hodge_conjugation_and_descent (ev : Dual ℚ T →ₗ[ℚ] R)
    (orbit : ι → ℂ ⊗[ℚ] T) (points : ι → Dual ℂ (ℂ ⊗[ℚ] R))
    (separates : ∀ y, (∀ i, points i y = 0) → y = 0)
    (agrees : ∀ i f, points i (1 ⊗ₜ[ℚ] ev f) = bettiDual (1 ⊗ₜ[ℚ] f) (orbit i))
    (F : Submodule ℂ (ℂ ⊗[ℚ] T)) (hF : ∀ i, orbit i ∈ F) :
    (Submodule.span ℂ (Set.range orbit)).dualAnnihilator =
      (ev.ker.baseChange ℂ).map bettiDual.toLinearMap ∧
    Submodule.span ℂ (Set.range orbit) = ev.ker.dualCoannihilator.baseChange ℂ ∧
    Submodule.span ℂ (Set.range orbit) ≤ F ⊓ F.map bettiConj := by
  have ha := orbit_span_annihilator ev orbit points separates agrees
  have hd := Subspace.dualAnnihilator_inj.mp
    (ha.trans (dual_annihilator_descends ev.ker).symm)
  refine ⟨ha, hd, ?_⟩
  rw [hd]
  apply hodge_conjugation
  rw [← hd, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hF i

end Descent

/-! ## Theorem 6.5. Orthogonal and Leray splittings -/

section Splittings

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Nondegeneracy on the kernel gives a genuine complement, even if the
pairing on the ambient space is degenerate or asymmetric. -/
theorem isCompl_leftOrthogonal_finDim [FiniteDimensional F V]
    (B : V →ₗ[F] V →ₗ[F] F) (K : Submodule F V)
    (h : ∀ x ∈ K, (∀ y ∈ K, B x y = 0) → x = 0) :
    IsCompl K (leftOrthogonal B K) := by
  let f : V →ₗ[F] Dual F K := K.dualRestrict.comp B
  have hinj : Function.Injective (f.comp K.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => show x = 0 from ?_
    apply Subtype.ext
    apply h x x.property
    intro y hy
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (⟨y, hy⟩ : K)
  have hsurj : Function.Surjective (f.comp K.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  refine IsCompl.of_eq (eq_bot_iff.mpr ?_) (eq_top_iff.mpr ?_)
  · exact fun x hx => h x hx.1 hx.2
  · intro x _
    obtain ⟨z, hz⟩ := hsurj (f x)
    refine Submodule.mem_sup.mpr ⟨z, z.property, x - z, ?_, add_sub_cancel ..⟩
    intro y hy
    change f (x - z) ⟨y, hy⟩ = 0
    change f z = f x at hz
    rw [map_sub, hz, sub_self]
    rfl

open Polynomial

private theorem ker_split_product (T : Module.End F V) (a : ℕ → F)
    (ha : Function.Injective a) (s : Finset ℕ) :
    s.sup (fun q => T.eigenspace (a q)) =
      LinearMap.ker (aeval T (∏ q ∈ s, (X - C (a q)))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.prod_empty, map_one]
    exact (LinearMap.ker_eq_bot.mpr (Function.injective_id)).symm
  | @insert i s hi ih =>
    have hc : IsCoprime (X - C (a i)) (∏ j ∈ s, (X - C (a j))) := by
      apply IsCoprime.prod_right
      intro j hj
      exact isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (ha.ne (by rintro rfl; contradiction))).isUnit
    rw [Finset.sup_insert, Finset.prod_insert hi, ih,
      ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.eigenspace_def]

/-- Multiplication by two splits the Leray summands. Evaluating the product
in the polynomial ring avoids any commutativity assumption on endomorphisms.
The proof works also in infinite dimension and for an empty index set. -/
theorem leray_pow_two_eigenspace_directSum [CharZero F] (T : Module.End F V)
    (s : Finset ℕ) (h : aeval T (∏ q ∈ s, (X - C ((2 : F) ^ q))) = 0) :
    DirectSum.IsInternal (fun q : s => T.eigenspace ((2 : F) ^ (q : ℕ))) := by
  have hi : Function.Injective (fun q : ℕ => (2 : F) ^ q) := by
    intro i j hij
    apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
    apply Nat.cast_injective (R := F)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact hij
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨T.eigenspaces_iSupIndep.comp (hi.comp Subtype.val_injective), ?_⟩
  have he := ker_split_product T _ hi s
  rw [Finset.sup_eq_iSup, h, LinearMap.ker_zero] at he
  rw [iSup_subtype]
  exact he

end Splittings

/-! ## Proposition 2.1. The pairing and the Künneth projector -/

section Kunneth

variable {c : ℕ}

/-- The two strata in each pair differ just by the distinguished index. -/
def insertPair (m : Fin c) :
    {I : Finset (Fin c) // m ∉ I} ≃ {J : Finset (Fin c) // m ∈ J} where
  toFun I := ⟨insert m I.val, Finset.mem_insert_self ..⟩
  invFun J := ⟨J.val.erase m, by simp⟩
  left_inv I := Subtype.ext (Finset.erase_insert I.property)
  right_inv J := Subtype.ext (Finset.insert_erase J.property)

variable (F : Type*) [Field F] {H : Type*} [AddCommGroup H] [Module F H]

open PiTensorProduct

/-- Act at just one tensor position, leaving the others alone. -/
def tensorSlot (e : Module.End F H) (j : Fin c) : Module.End F (⨂[F] _ : Fin c, H) :=
  PiTensorProduct.map (s := fun _ : Fin c => H) (t := fun _ => H)
    (Function.update (fun _ => 1) j e)

private lemma tensorSlot_sub (e : Module.End F H) (j : Fin c) :
    1 - tensorSlot F e j = tensorSlot F (1 - e) j := by
  have h := (PiTensorProduct.mapMultilinear F (fun _ : Fin c => H) (fun _ => H)).map_update_sub
    (fun _ => 1) j 1 e
  rw [Function.update_eq_self] at h
  unfold tensorSlot
  rw [← PiTensorProduct.map_one (s := fun _ : Fin c => H)]
  exact h.symm

lemma tensorSlot_complement_commute (e : Module.End F H) (i j : Fin c) :
    Commute (1 - tensorSlot F e i) (1 - tensorSlot F e j) := by
  rw [tensorSlot_sub, tensorSlot_sub]
  unfold Commute SemiconjBy tensorSlot
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [Function.update_apply, hi, hj]

/-- The product of complementary projectors on the positions of a tensor. -/
def tensorComplement (c : ℕ) (e : Module.End F H) : Module.End F (⨂[F] _ : Fin c, H) :=
  Finset.univ.noncommProd (fun j => 1 - tensorSlot F e j)
    (fun i _ j _ _ => tensorSlot_complement_commute F e i j)

theorem tensorComplement_eq_map (c : ℕ) (e : Module.End F H) :
    tensorComplement F c e = PiTensorProduct.map (s := fun _ : Fin c => H)
      (t := fun _ => H) (fun _ => 1 - e) := by
  suffices h : ∀ s : Finset (Fin c), s.noncommProd (fun j => 1 - tensorSlot F e j)
      (fun i _ j _ _ => tensorSlot_complement_commute F e i j) =
      PiTensorProduct.map (s := fun _ : Fin c => H) (t := fun _ => H)
        (fun i => if i ∈ s then 1 - e else 1) by
    simpa [tensorComplement] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, PiTensorProduct.map_one]
    exact Finset.noncommProd_empty ..
  | @insert j s hj ih =>
    erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ih]
    rw [tensorSlot_sub]
    unfold tensorSlot
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext i
    by_cases he : i = j
    · subst i; simp [hj]
    · simp [he]

variable (H₀ H₁ : Type*) [AddCommGroup H₀] [AddCommGroup H₁] [Module F H₀] [Module F H₁]

/-- Pullback by the constant section on the cohomology of a single factor. -/
def degreeZero : Module.End F (H₀ × H₁) :=
  (LinearMap.inl F H₀ H₁).comp (LinearMap.fst F H₀ H₁)

/-- Retain the degree-one component of every factor. -/
def degreeOne : Module.End F (H₀ × H₁) :=
  (LinearMap.inr F H₀ H₁).comp (LinearMap.snd F H₀ H₁)

/-- The acyclic pairing and the actual tensor product endomorphism. The map
identity acts on all tensors, including sums of decomposables. -/
theorem prop_2_1_acyclic_pairing_and_kunneth (c : ℕ) :
    (∀ (m : Fin c) (I : {I : Finset (Fin c) // m ∉ I}),
      (insertPair m I).val = insert m I.val ∧
      ((insertPair m I).val.erase m).card = I.val.card) ∧
    tensorComplement F c (degreeZero F H₀ H₁) =
      PiTensorProduct.map (s := fun _ : Fin c => H₀ × H₁) (t := fun _ => H₀ × H₁)
        (fun _ => degreeOne F H₀ H₁) ∧
    (∀ x : Fin c → H₀ × H₁, (∀ j, (x j).1 = 0) →
      tensorComplement F c (degreeZero F H₀ H₁) (tprod F x) = tprod F x) ∧
    (∀ x : Fin c → H₀ × H₁, (∃ j, (x j).2 = 0) →
      tensorComplement F c (degreeZero F H₀ H₁) (tprod F x) = 0) := by
  have he : 1 - degreeZero F H₀ H₁ = degreeOne F H₀ H₁ := by
    ext x <;> simp [degreeZero, degreeOne]
  rw [tensorComplement_eq_map, he]
  refine ⟨fun m I => ⟨rfl, congrArg Finset.card (Finset.erase_insert I.property)⟩,
    rfl, ?_, ?_⟩
  · intro x hx
    rw [PiTensorProduct.map_tprod]
    congr 1
    funext i
    exact Prod.ext (hx i).symm rfl
  · rintro x ⟨j, hj⟩
    rw [PiTensorProduct.map_tprod]
    exact MultilinearMap.map_coord_zero _ j (Prod.ext rfl hj)

end Kunneth

/-- Joint linear-algebraic conclusions of Theorem 6.5 and Proposition 2.1.
The filtration, polarization and Künneth realization are geometric inputs. -/
theorem thm_6_5_full_direct_sum_and_leray_and_prop21
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F) (K : Submodule F V)
    (h : ∀ x ∈ K, (∀ y ∈ K, B x y = 0) → x = 0) (T : Module.End F V)
    (s : Finset ℕ) (hT : Polynomial.aeval T
      (∏ q ∈ s, (Polynomial.X - Polynomial.C ((2 : F) ^ q))) = 0)
    (H₀ H₁ : Type*) [AddCommGroup H₀] [AddCommGroup H₁]
    [Module F H₀] [Module F H₁] (c : ℕ) :
    IsCompl K (leftOrthogonal B K) ∧
    DirectSum.IsInternal (fun q : s => T.eigenspace ((2 : F) ^ (q : ℕ))) ∧
    (∀ (m : Fin c) (I : {I : Finset (Fin c) // m ∉ I}),
      (insertPair m I).val = insert m I.val ∧
      ((insertPair m I).val.erase m).card = I.val.card) ∧
    tensorComplement F c (degreeZero F H₀ H₁) =
      PiTensorProduct.map (s := fun _ : Fin c => H₀ × H₁) (t := fun _ => H₀ × H₁)
        (fun _ => degreeOne F H₀ H₁) := by
  have hp := prop_2_1_acyclic_pairing_and_kunneth F H₀ H₁ c
  exact ⟨isCompl_leftOrthogonal_finDim B K h, leray_pow_two_eigenspace_directSum T s hT,
    hp.1, hp.2.1⟩

end NonPeriods

end

end
