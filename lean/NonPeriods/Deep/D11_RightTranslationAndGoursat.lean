-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.D03_LieSl2IdealSplitting
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Right-Translation Matrix Coefficients (Lemma 4.1), Ribet–Goursat for `∏ 𝔰𝔩₂` (Theorem 5.3 Step B), and Twisting Operators (Theorem 5.3(1))

Three pure-Mathlib algebraic cores eliminating the remaining Bucket-A steps:
1. **Lemma 4.1 (`matrixCoeff_intertwines_rightTranslate`, `pullback_rightTranslate_conj`,
   `shiftProd_conj`, `eigenvalue_mem_of_subquotient_annihilated`):**
   The matrix-coefficient map `v ↦ (g ↦ e (ρ g v))` intertwines the group representation
   `ρ` with right translation `(R_h F)(g) = F(g * h)`; pulling back along `q_x(g) = φ(g) * x`
   intertwines `R_h` with `R_{x⁻¹ φ(h) x}`; conjugation preserves annihilating shift-products;
   and every eigenvalue of any subquotient of a module with generalized weights in `W` lies in `W`.
2. **Theorem 5.3 Step B (`goursat_sl2_pair`, `ribet_goursat_sl2_pi`,
   `ribet_goursat_sl2_dichotomy`):**
   Goursat's lemma for `𝔰𝔩₂ × 𝔰𝔩₂` and Ribet's lemma for `Fin r → 𝔰𝔩₂(K)` over any
   characteristic-zero field `K`: any Lie subalgebra `𝔤 ≤ (Fin r → sl2 K)` projecting
   surjectively onto every coordinate factor either equals `⊤` or lies inside the graph
   `x j = θ (x i)` of a Lie algebra isomorphism `θ : sl2 K ≃ₗ⁅K⁆ sl2 K` for some `i ≠ j`.
3. **Theorem 5.3(1) / Proposition 6.3 (`twistMul_comp_shift_eq`, `twistMul_maps_eigenvector`):**
   Componentwise character twisting operator `T_χ` on `A → V` satisfies
   `T_p ∘ T_χ = χ(p) • (T_χ ∘ T_p)` and maps `a_p`-eigenvectors to `χ(p) * a_p`-eigenvectors.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

/-! ## 1. Lemma 4.1: Right-Translation Matrix Coefficients and Subquotient Weight Preservation -/

section Lemma41RightTranslation

variable {G H K V : Type*}

/-- Right-translation linear operator `(R_h F)(g) = F (g * h)` on functions `G → K`. -/
def rightTranslate [Mul G] [CommSemiring K] (h : G) : (G → K) →ₗ[K] (G → K) where
  toFun F g := F (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rightTranslate_apply [Mul G] [CommSemiring K] (h : G) (F : G → K) (g : G) :
    rightTranslate (K := K) h F g = F (g * h) := rfl

/-- Right translation is a group homomorphism `G →* Module.End K (G → K)`. -/
def rightTranslateRep (G K : Type*) [Monoid G] [CommSemiring K] :
    G →* Module.End K (G → K) where
  toFun := rightTranslate
  map_one' := by ext F g; simp
  map_mul' h₁ h₂ := by
    ext F g
    simp [Module.End.mul_apply, mul_assoc]

/-- Matrix-coefficient linear map `v ↦ (g ↦ e (ρ g v))` attached to a representation
`ρ : G →* Module.End K V` and a linear functional `e : V →ₗ[K] K`. -/
def matrixCoeff [Monoid G] [CommSemiring K] [AddCommMonoid V] [Module K V]
    (ρ : G →* Module.End K V) (e : V →ₗ[K] K) : V →ₗ[K] (G → K) where
  toFun v g := e (ρ g v)
  map_add' u v := by ext g; simp
  map_smul' c v := by ext g; simp

/-- **Lemma 4.1 (Matrix-Coefficient Intertwining):** `v ↦ (g ↦ e (ρ g v))` intertwines the
action `ρ h` on `V` with right translation `R_h` on `G → K`. -/
theorem matrixCoeff_intertwines_rightTranslate [Monoid G] [CommSemiring K]
    [AddCommMonoid V] [Module K V]
    (ρ : G →* Module.End K V) (e : V →ₗ[K] K) (h : G) (v : V) :
    rightTranslate h (matrixCoeff ρ e v) = matrixCoeff ρ e (ρ h v) := by
  ext g
  simp [matrixCoeff, map_mul, Module.End.mul_apply]

/-- **Lemma 4.1 (Orbit-Pullback Conjugation Identity):** For `q_x(g) = φ(g) * x`,
right translation by `h` on `f ∘ q_x` equals pullback of right translation by
`x⁻¹ * φ(h) * x` on `f`. -/
theorem pullback_rightTranslate_conj [Group G] [Group H] [CommSemiring K]
    (φ : G →* H) (x : H) (f : H → K) (h g : G) :
    rightTranslate (K := K) h (fun u => f (φ u * x)) g =
      rightTranslate (K := K) (x⁻¹ * φ h * x) f (φ g * x) := by
  simp only [rightTranslate_apply, map_mul]
  congr 1
  group

/-- Conjugation of an endomorphism `δ` by an invertible linear equivalence `e` preserves
the shift-product polynomial `shiftProd`. -/
theorem shiftProd_conj [Field K] [AddCommGroup V] [Module K V]
    {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (δ : Module.End K V) (ms : List ℤ) (v : V) :
    shiftProd ((e.toLinearMap.comp δ).comp e.symm.toLinearMap) ms (e v) =
      e (shiftProd δ ms v) := by
  induction ms generalizing v with
  | nil => simp
  | cons m ms ih =>
    simp only [shiftProd_cons, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ih, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_sub, map_smul]

/-- Action of `shiftProd δ ms` on an eigenvector `v` of eigenvalue `μ : ℤ`. -/
theorem shiftProd_apply_eigenvector [Field K] [AddCommGroup V] [Module K V]
    (δ : Module.End K V) (ms : List ℤ) (μ : ℤ) (v : V) (hv : δ v = (μ : K) • v) :
    shiftProd δ ms v =
      ((ms.map (fun m : ℤ => ((μ : K) - (m : K)))).prod) • v := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [shiftProd_cons, Module.End.mul_apply, ih, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, hv, smul_smul,
      List.map_cons, List.prod_cons, ← sub_smul]
    congr 1
    ring

/-- **Lemma 4.1 (Subquotient Weight-Interval Preservation):**
If `δM` on `M` is annihilated by `shiftProd δM ms` (e.g., all generalized weights of `M`
lie in `ms`), and `W` is any subquotient of `M` (`S ≤ M` `δM`-stable with surjective
equivariant `π : S →ₗ[K] W`), then every integer eigenvalue `μ` occurring on `W`
(with a nonzero eigenvector) must belong to `ms`. -/
theorem eigenvalue_mem_of_subquotient_annihilated [Field K] [CharZero K]
    {M W : Type*} [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    (δM : Module.End K M) (δW : Module.End K W) (ms : List ℤ)
    (hann : ∀ x : M, shiftProd δM ms x = 0)
    (S : Submodule K M) (hS : ∀ x ∈ S, δM x ∈ S)
    (π : S →ₗ[K] W) (hπ_surj : Function.Surjective π)
    (hπ_eq : ∀ x : S, π ⟨δM x.1, hS x.1 x.2⟩ = δW (π x))
    (μ : ℤ) (w : W) (hw_ne : w ≠ 0) (hw_eig : δW w = (μ : K) • w) :
    μ ∈ ms := by
  let δS : Module.End K S :=
    { toFun := fun x => ⟨δM x.1, hS x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add δM x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul δM c x.1) }
  have hS_val : ∀ (L : List ℤ) (x : S), (shiftProd δS L x).1 = shiftProd δM L x.1 := by
    intro L
    induction L with
    | nil => intro x; rfl
    | cons a L ih =>
      intro x
      change δM (shiftProd δS L x).1 - (a : K) • (shiftProd δS L x).1 = _
      rw [ih x]
      rfl
  have hπ_prod : ∀ (L : List ℤ) (x : S), π (shiftProd δS L x) = shiftProd δW L (π x) := by
    intro L
    induction L with
    | nil => intro x; simp
    | cons a L ih =>
      intro x
      simp only [shiftProd_cons, Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
      have h1 : π (δS (shiftProd δS L x)) = δW (π (shiftProd δS L x)) :=
        hπ_eq (shiftProd δS L x)
      rw [h1, ih]
  rcases hπ_surj w with ⟨x, rfl⟩
  have h0 : shiftProd δS ms x = 0 := Subtype.ext ((hS_val ms x).trans (hann x.1))
  have hW0 : shiftProd δW ms (π x) = 0 := by rw [← hπ_prod ms x, h0, map_zero]
  rw [shiftProd_apply_eigenvector δW ms μ (π x) hw_eig] at hW0
  have hprod0 : (ms.map (fun m : ℤ => ((μ : K) - (m : K)))).prod = 0 :=
    (smul_eq_zero.mp hW0).resolve_right hw_ne
  rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0) with ⟨m, hm, hsub⟩
  have hμm : μ = m := Int.cast_injective (sub_eq_zero.mp hsub)
  exact hμm ▸ hm

end Lemma41RightTranslation

/-! ## 2. Theorem 5.3 Step B: Goursat and Ribet's Lemma for `Fin r → 𝔰𝔩₂(K)` -/

section RibetGoursatSl2

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit `Fin 3`-basis `(sl2H K, sl2E K, sl2F K)` of `sl2 K`, establishing
`Module.Finite K (sl2 K)` with `finrank = 3`. -/
noncomputable def sl2Basis (K : Type*) [Field K] : Module.Basis (Fin 3) K (sl2 K) :=
  Module.Basis.ofEquivFun
    { toFun := fun X => ![X.val 0 0, X.val 0 1, X.val 1 0]
      map_add' := fun X Y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c X => by ext i; fin_cases i <;> rfl
      invFun := fun v => v 0 • sl2H K + v 1 • sl2E K + v 2 • sl2F K
      left_inv := fun X => (sl2_decomp X).symm
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp }

instance instModuleFiniteSl2 (K : Type*) [Field K] : Module.Finite K (sl2 K) :=
  Module.Finite.of_basis (sl2Basis K)

/-- Any injective Lie algebra endomorphism of `sl2 K` is automatically bijective
(hence a Lie algebra isomorphism `sl2 K ≃ₗ⁅K⁆ sl2 K`). -/
private noncomputable def sl2EquivOfInjective (f : sl2 K →ₗ⁅K⁆ sl2 K)
    (hf : Function.Injective f) : sl2 K ≃ₗ⁅K⁆ sl2 K :=
  LieEquiv.ofBijective f ⟨hf, LinearMap.injective_iff_surjective.mp hf⟩

/-- **2-Factor Goursat Lemma for `𝔰𝔩₂(K) × 𝔰𝔩₂(K)`:**
Let `𝔤` be a Lie subalgebra of `sl2 K × sl2 K` projecting surjectively onto both factors.
Then either `𝔤 = ⊤` or there exists a Lie algebra isomorphism `θ : sl2 K ≃ₗ⁅K⁆ sl2 K`
such that `∀ x ∈ 𝔤, x.2 = θ x.1`. -/
theorem goursat_sl2_pair (𝔤 : LieSubalgebra K (sl2 K × sl2 K))
    (h1 : Function.Surjective (fun x : 𝔤 => x.1.1))
    (h2 : Function.Surjective (fun x : 𝔤 => x.1.2)) :
    𝔤 = ⊤ ∨ ∃ θ : sl2 K ≃ₗ⁅K⁆ sl2 K, ∀ x ∈ 𝔤, x.2 = θ x.1 := by
  let N₁ : LieIdeal K (sl2 K) :=
    { carrier := { X | (X, (0 : sl2 K)) ∈ 𝔤 }
      add_mem' := fun {X Y} hX hY => by
        have h := 𝔤.add_mem hX hY
        simpa using h
      zero_mem' := 𝔤.zero_mem
      smul_mem' := fun c {X} hX => by
        have h := 𝔤.smul_mem c hX
        simpa using h
      lie_mem := fun {Z X} hX => by
        rcases h1 Z with ⟨⟨⟨Z', W⟩, hmem⟩, hZ'⟩
        dsimp only at hZ'
        subst hZ'
        have hbr := 𝔤.lie_mem hmem hX
        have heq : ⁅(Z', W), (X, (0 : sl2 K))⁆ = (⁅Z', X⁆, (0 : sl2 K)) := by
          apply Prod.ext <;> simp
        rwa [heq] at hbr }
  let N₂ : LieIdeal K (sl2 K) :=
    { carrier := { Y | ((0 : sl2 K), Y) ∈ 𝔤 }
      add_mem' := fun {X Y} hX hY => by
        have h := 𝔤.add_mem hX hY
        simpa using h
      zero_mem' := 𝔤.zero_mem
      smul_mem' := fun c {X} hX => by
        have h := 𝔤.smul_mem c hX
        simpa using h
      lie_mem := fun {Z Y} hY => by
        rcases h2 Z with ⟨⟨⟨W, Z'⟩, hmem⟩, hZ'⟩
        dsimp only at hZ'
        subst hZ'
        have hbr := 𝔤.lie_mem hmem hY
        have heq : ⁅(W, Z'), ((0 : sl2 K), Y)⁆ = ((0 : sl2 K), ⁅Z', Y⁆) := by
          apply Prod.ext <;> simp
        rwa [heq] at hbr }
  rcases sl2_ideal_eq_bot_or_eq_top N₁ with hN1 | hN1
  · rcases sl2_ideal_eq_bot_or_eq_top N₂ with hN2 | hN2
    · right
      have huniq2 : ∀ {X Y₁ Y₂ : sl2 K}, (X, Y₁) ∈ 𝔤 → (X, Y₂) ∈ 𝔤 → Y₁ = Y₂ := by
        intro X Y₁ Y₂ ha hb
        have hsub := 𝔤.sub_mem ha hb
        have heq : (X, Y₁) - (X, Y₂) = ((0 : sl2 K), Y₁ - Y₂) := by apply Prod.ext <;> simp
        rw [heq] at hsub
        have hmem : Y₁ - Y₂ ∈ N₂ := hsub
        rw [hN2] at hmem
        exact sub_eq_zero.mp (by simpa using hmem)
      have huniq1 : ∀ {X₁ X₂ Y : sl2 K}, (X₁, Y) ∈ 𝔤 → (X₂, Y) ∈ 𝔤 → X₁ = X₂ := by
        intro X₁ X₂ Y ha hb
        have hsub := 𝔤.sub_mem ha hb
        have heq : (X₁, Y) - (X₂, Y) = (X₁ - X₂, (0 : sl2 K)) := by apply Prod.ext <;> simp
        rw [heq] at hsub
        have hmem : X₁ - X₂ ∈ N₁ := hsub
        rw [hN1] at hmem
        exact sub_eq_zero.mp (by simpa using hmem)
      let lift : sl2 K → 𝔤 := fun X => Classical.choose (h1 X)
      have hlift_fst : ∀ X : sl2 K, (lift X).1.1 = X := fun X => Classical.choose_spec (h1 X)
      have hlift_mem : ∀ X : sl2 K, (X, (lift X).1.2) ∈ 𝔤 := by
        intro X
        have hm := (lift X).2
        have hp : ((lift X).1.1, (lift X).1.2) = (lift X).1 := Prod.mk.eta
        rw [hlift_fst X] at hp
        rwa [hp]
      let f : sl2 K →ₗ⁅K⁆ sl2 K :=
        { toFun := fun X => (lift X).1.2
          map_add' := fun X Y =>
            huniq2 (hlift_mem (X + Y)) (by simpa using 𝔤.add_mem (hlift_mem X) (hlift_mem Y))
          map_smul' := fun c X =>
            huniq2 (hlift_mem (c • X)) (by simpa using 𝔤.smul_mem c (hlift_mem X))
          map_lie' := fun {X Y} =>
            huniq2 (hlift_mem ⁅X, Y⁆) (by
              have hbr := 𝔤.lie_mem (hlift_mem X) (hlift_mem Y)
              simpa using hbr) }
      have hf_inj : Function.Injective f := by
        intro X₁ X₂ heq
        have heq' : (lift X₁).1.2 = (lift X₂).1.2 := heq
        exact huniq1 (hlift_mem X₁) (heq' ▸ hlift_mem X₂)
      refine ⟨sl2EquivOfInjective f hf_inj, fun x hx => ?_⟩
      exact huniq2 hx (hlift_mem x.1)
    · left
      rw [eq_top_iff]
      intro p _
      rcases h1 p.1 with ⟨⟨⟨a, b⟩, hab⟩, ha⟩
      dsimp only at ha
      subst ha
      have hdiff : ((0 : sl2 K), p.2 - b) ∈ 𝔤 := by
        change p.2 - b ∈ N₂
        rw [hN2]
        trivial
      have hadd := 𝔤.add_mem hab hdiff
      have heq : (p.1, b) + ((0 : sl2 K), p.2 - b) = p := by
        apply Prod.ext <;> simp
      rwa [heq] at hadd
  · left
    rw [eq_top_iff]
    intro p _
    rcases h2 p.2 with ⟨⟨⟨a, b⟩, hab⟩, hb⟩
    dsimp only at hb
    subst hb
    have hdiff : (p.1 - a, (0 : sl2 K)) ∈ 𝔤 := by
      change p.1 - a ∈ N₁
      rw [hN1]
      trivial
    have hadd := 𝔤.add_mem hab hdiff
    have heq : (a, p.2) + (p.1 - a, (0 : sl2 K)) = p := by
      apply Prod.ext <;> simp
    rwa [heq] at hadd

/-- Projection dropping the last coordinate of `Fin (n + 1) → sl2 K`. -/
private def sl2InitProj (n : ℕ) : (Fin (n + 1) → sl2 K) →ₗ⁅K⁆ (Fin n → sl2 K) where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

/-- **Ribet–Goursat Theorem for `Fin r → 𝔰𝔩₂(K)` (`ribet_goursat_sl2_pi`):**
If a Lie subalgebra `𝔤 ≤ (Fin r → sl2 K)` over a characteristic-zero field `K` projects
surjectively onto every single factor `sl2 K` and onto every pair `(i, j)` (`i ≠ j`)
of factors `sl2 K × sl2 K`, then `𝔤 = ⊤`. -/
theorem ribet_goursat_sl2_pi :
    ∀ {r : ℕ} (𝔤 : LieSubalgebra K (Fin r → sl2 K)),
      (∀ i : Fin r, Function.Surjective (fun x : 𝔤 => x.1 i)) →
      (∀ i j : Fin r, i ≠ j → Function.Surjective (fun x : 𝔤 => (x.1 i, x.1 j))) →
      𝔤 = ⊤
  | 0, 𝔤, _, _ => by
    rw [eq_top_iff]
    intro x _
    have hx : x = 0 := Subsingleton.elim x 0
    exact hx ▸ 𝔤.zero_mem
  | 1, 𝔤, h1, _ => by
    rw [eq_top_iff]
    intro x _
    rcases h1 0 (x 0) with ⟨⟨y, hy⟩, hy0⟩
    dsimp only at hy0
    have hxy : x = y := by
      ext i : 1
      fin_cases i
      exact hy0.symm
    exact hxy ▸ hy
  | n + 2, 𝔤, h1, h2 => by
    let 𝔤' : LieSubalgebra K (Fin (n + 1) → sl2 K) := 𝔤.map (sl2InitProj (K := K) (n + 1))
    have h1' : ∀ i : Fin (n + 1), Function.Surjective (fun y : 𝔤' => y.1 i) := by
      intro i X
      rcases h1 i.castSucc X with ⟨⟨x, hx⟩, hxX⟩
      refine ⟨⟨sl2InitProj (K := K) (n + 1) x, ⟨x, hx, rfl⟩⟩, hxX⟩
    have h2' : ∀ i j : Fin (n + 1), i ≠ j →
        Function.Surjective (fun y : 𝔤' => (y.1 i, y.1 j)) := by
      intro i j hij p
      have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
      rcases h2 i.castSucc j.castSucc hij' p with ⟨⟨x, hx⟩, hxp⟩
      refine ⟨⟨sl2InitProj (K := K) (n + 1) x, ⟨x, hx, rfl⟩⟩, hxp⟩
    have h𝔤'_top : 𝔤' = ⊤ := ribet_goursat_sl2_pi 𝔤' h1' h2'
    have hinit_surj : Function.Surjective (fun x : 𝔤 => sl2InitProj (K := K) (n + 1) x.1) := by
      intro v
      have hv : v ∈ 𝔤' := by rw [h𝔤'_top]; trivial
      rcases hv with ⟨x, hx, hxv⟩
      exact ⟨⟨x, hx⟩, hxv⟩
    let last : Fin (n + 2) := Fin.last (n + 1)
    let K_last : LieIdeal K (sl2 K) :=
      { carrier := { X | sl2Inl last X ∈ 𝔤 }
        add_mem' := fun {X Y} hX hY => by
          change sl2Inl last (X + Y) ∈ 𝔤
          rw [map_add]
          exact 𝔤.add_mem hX hY
        zero_mem' := by
          change sl2Inl last 0 ∈ 𝔤
          rw [map_zero]
          exact 𝔤.zero_mem
        smul_mem' := fun c {X} hX => by
          change sl2Inl last (c • X) ∈ 𝔤
          rw [map_smul]
          exact 𝔤.smul_mem c hX
        lie_mem := fun {Z X} hX => by
          change sl2Inl last ⁅Z, X⁆ ∈ 𝔤
          rcases h1 last Z with ⟨⟨w, hw⟩, hwZ⟩
          dsimp only at hwZ
          have hbr := 𝔤.lie_mem hw hX
          have heq : ⁅w, sl2Inl last X⁆ = sl2Inl last ⁅Z, X⁆ := by
            ext j : 1
            by_cases hj : j = last
            · subst hj; simp [hwZ]
            · simp [Pi.single_eq_of_ne hj]
          rwa [heq] at hbr }
    rcases sl2_ideal_eq_bot_or_eq_top K_last with hKbot | hKtop
    · -- Contradiction: `K_last = ⊥` forces `x last = ψ (sl2InitProj x)` to factor through one `i₀`
      exfalso
      have huniq : ∀ {x y : Fin (n + 2) → sl2 K}, x ∈ 𝔤 → y ∈ 𝔤 →
          sl2InitProj (K := K) (n + 1) x = sl2InitProj (K := K) (n + 1) y →
          x last = y last := by
        intro x y hx hy hinit
        have hsub : x - y ∈ 𝔤 := 𝔤.sub_mem hx hy
        have heq : x - y = sl2Inl last (x last - y last) := by
          ext j : 1
          refine Fin.lastCases ?_ ?_ j
          · simp [last]
          · intro i
            have hi : x i.castSucc = y i.castSucc := congrFun hinit i
            have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [Pi.single_eq_of_ne hne, hi]
        rw [heq] at hsub
        have hmem : x last - y last ∈ K_last := hsub
        rw [hKbot] at hmem
        exact sub_eq_zero.mp (by simpa using hmem)
      let lift : (Fin (n + 1) → sl2 K) → 𝔤 := fun v => Classical.choose (hinit_surj v)
      have hlift_init : ∀ v, sl2InitProj (K := K) (n + 1) (lift v).1 = v :=
        fun v => Classical.choose_spec (hinit_surj v)
      let ψ : (Fin (n + 1) → sl2 K) →ₗ⁅K⁆ sl2 K :=
        { toFun := fun v => (lift v).1 last
          map_add' := fun u v =>
            huniq (lift (u + v)).2 (𝔤.add_mem (lift u).2 (lift v).2)
              (by rw [hlift_init, map_add, hlift_init, hlift_init])
          map_smul' := fun c u =>
            huniq (lift (c • u)).2 (𝔤.smul_mem c (lift u).2)
              (by rw [hlift_init, map_smul, hlift_init])
          map_lie' := fun {u v} =>
            huniq (lift ⁅u, v⁆).2 (𝔤.lie_mem (lift u).2 (lift v).2)
              (by rw [hlift_init, LieHom.map_lie, hlift_init, hlift_init]) }
      have hψ_eval : ∀ x : Fin (n + 2) → sl2 K, x ∈ 𝔤 →
          x last = ψ (sl2InitProj (K := K) (n + 1) x) := by
        intro x hx
        exact huniq hx (lift (sl2InitProj (K := K) (n + 1) x)).2 (hlift_init _).symm
      have hex_i₀ : ∃ i₀ : Fin (n + 1), ψ.comp (sl2Inl i₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hψ0 : ∀ v : Fin (n + 1) → sl2 K, ψ v = 0 := by
          intro v
          have hv : v = ∑ i : Fin (n + 1), sl2Inl i (v i) := by
            ext j : 1
            simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : (ψ.comp (sl2Inl i)) (v i) = 0 := by rw [hall i]; rfl
          exact hi
        rcases h1 last (sl2H K) with ⟨⟨x, hx⟩, hxH⟩
        dsimp only at hxH
        have h0 : x last = 0 := (hψ_eval x hx).trans (hψ0 _)
        exact sl2H_ne_zero (hxH.symm.trans h0)
      rcases hex_i₀ with ⟨i₀, hi₀_ne⟩
      let f : sl2 K →ₗ⁅K⁆ sl2 K := ψ.comp (sl2Inl i₀)
      have hf_ker_ne_top : f.ker ≠ ⊤ := by
        intro htop
        apply hi₀_ne
        refine LieHom.ext fun X => ?_
        have hX : X ∈ f.ker := by rw [htop]; trivial
        exact hX
      have hf_ker_bot : f.ker = ⊥ :=
        (sl2_ideal_eq_bot_or_eq_top f.ker).resolve_right hf_ker_ne_top
      have hf_inj : Function.Injective f := by
        intro X Y hXY
        have hmem : X - Y ∈ f.ker := by
          change f (X - Y) = 0
          rw [map_sub, hXY, sub_self]
        rw [hf_ker_bot] at hmem
        exact sub_eq_zero.mp (by simpa using hmem)
      have hf_surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf_inj
      have hother_zero : ∀ j : Fin (n + 1), j ≠ i₀ → ∀ Y : sl2 K, ψ (sl2Inl j Y) = 0 := by
        intro j hj Y
        by_contra hne
        rcases sl2_exists_bracket_ne_zero hne with ⟨Z, hZ⟩
        rcases hf_surj Z with ⟨X, hX⟩
        have hcomm : ⁅sl2Inl i₀ X, sl2Inl j Y⁆ = 0 := by
          ext k : 1
          by_cases hk : k = i₀
          · subst hk; simp [Pi.single_eq_of_ne hj.symm]
          · simp [Pi.single_eq_of_ne hk]
        have h0 : ⁅Z, ψ (sl2Inl j Y)⁆ = 0 := by
          rw [← hX]
          change ⁅ψ (sl2Inl i₀ X), ψ (sl2Inl j Y)⁆ = 0
          rw [← LieHom.map_lie, hcomm, map_zero]
        exact hZ h0
      have hfactor_i₀ : ∀ x ∈ 𝔤, x last = f (x i₀.castSucc) := by
        intro x hx
        rw [hψ_eval x hx]
        have hv : sl2InitProj (K := K) (n + 1) x =
            ∑ j : Fin (n + 1), sl2Inl j (x j.castSucc) := by
          ext j : 1
          simp [sl2InitProj, Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum, Finset.sum_eq_single i₀]
        · rfl
        · intro j _ hj
          exact hother_zero j hj (x j.castSucc)
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
      rcases h2 i₀.castSucc last (Fin.castSucc_ne_last i₀) (0, sl2H K) with ⟨⟨x, hx⟩, hpair⟩
      dsimp only at hpair
      have hxi0 : x i₀.castSucc = 0 := congrArg Prod.fst hpair
      have hxlast : x last = sl2H K := congrArg Prod.snd hpair
      have hlast0 : x last = 0 := by
        rw [hfactor_i₀ x hx, hxi0, map_zero]
      exact sl2H_ne_zero (hxlast.symm.trans hlast0)
    · -- `K_last = ⊤`, so `𝔤 = ⊤`
      rw [eq_top_iff]
      intro y _
      rcases hinit_surj (sl2InitProj (K := K) (n + 1) y) with ⟨⟨x, hx⟩, hxy_init⟩
      have hdiff : sl2Inl last (y last - x last) ∈ 𝔤 := by
        change y last - x last ∈ K_last
        rw [hKtop]
        trivial
      have hadd := 𝔤.add_mem hx hdiff
      have heq : x + sl2Inl last (y last - x last) = y := by
        ext j : 1
        refine Fin.lastCases ?_ ?_ j
        · simp [last]
        · intro i
          have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
          have hi : x i.castSucc = y i.castSucc := congrFun hxy_init i
          simp [Pi.single_eq_of_ne hne, hi]
      rwa [heq] at hadd

/-- **Theorem 5.3 Step B Dichotomy (`ribet_goursat_sl2_dichotomy`):**
Any Lie subalgebra `𝔤 ≤ (Fin r → sl2 K)` projecting surjectively onto every single factor
either equals `⊤`, or else there exist distinct `i ≠ j : Fin r` and a Lie algebra
isomorphism `θ : sl2 K ≃ₗ⁅K⁆ sl2 K` such that `∀ x ∈ 𝔤, x j = θ (x i)`. -/
theorem ribet_goursat_sl2_dichotomy {r : ℕ} (𝔤 : LieSubalgebra K (Fin r → sl2 K))
    (h1 : ∀ i : Fin r, Function.Surjective (fun x : 𝔤 => x.1 i)) :
    𝔤 = ⊤ ∨ ∃ (i j : Fin r), i ≠ j ∧ ∃ θ : sl2 K ≃ₗ⁅K⁆ sl2 K, ∀ x ∈ 𝔤, x j = θ (x i) := by
  by_cases h2 : ∀ i j : Fin r, i ≠ j → Function.Surjective (fun x : 𝔤 => (x.1 i, x.1 j))
  · exact Or.inl (ribet_goursat_sl2_pi 𝔤 h1 h2)
  · right
    push Not at h2
    rcases h2 with ⟨i, j, hij, hnot⟩
    let πij : (Fin r → sl2 K) →ₗ⁅K⁆ (sl2 K × sl2 K) :=
      { toFun := fun x => (x i, x j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    let 𝔤ij : LieSubalgebra K (sl2 K × sl2 K) := 𝔤.map πij
    have h1i : Function.Surjective (fun p : 𝔤ij => p.1.1) := by
      intro X
      rcases h1 i X with ⟨⟨x, hx⟩, hxX⟩
      exact ⟨⟨πij x, ⟨x, hx, rfl⟩⟩, hxX⟩
    have h1j : Function.Surjective (fun p : 𝔤ij => p.1.2) := by
      intro Y
      rcases h1 j Y with ⟨⟨x, hx⟩, hxY⟩
      exact ⟨⟨πij x, ⟨x, hx, rfl⟩⟩, hxY⟩
    have hne_top : 𝔤ij ≠ ⊤ := by
      intro htop
      apply hnot
      intro p
      have hp : p ∈ 𝔤ij := by rw [htop]; trivial
      rcases hp with ⟨x, hx, hxp⟩
      exact ⟨⟨x, hx⟩, hxp⟩
    rcases (goursat_sl2_pair 𝔤ij h1i h1j).resolve_left hne_top with ⟨θ, hθ⟩
    exact ⟨i, j, hij, θ, fun x hx => hθ (πij x) ⟨x, hx, rfl⟩⟩

end RibetGoursatSl2

/-! ## 3. Theorem 5.3(1) & Proposition 6.3: Component Twisting Operator `T_χ` -/

section ComponentTwistOperator

variable {A K V : Type*} [CommGroup A] [Field K] [AddCommGroup V] [Module K V]

/-- Diagonal componentwise twisting endomorphism `(T_χ f)(a) = (χ a)⁻¹ • f a` on `A → V`. -/
def twistMulOp (χ : A →* Kˣ) : Module.End K (A → V) where
  toFun f a := ((χ a)⁻¹ : Kˣ) • f a
  map_add' f g := by ext a; simp [smul_add]
  map_smul' c f := by
    ext a
    simp only [Pi.smul_apply, Units.smul_def, smul_smul, RingHom.id_apply]
    rw [mul_comm]

/-- Component shift endomorphism `(T_p f)(a) = T (f (a * p))` induced by a level-`M`
Hecke operator shifting the Weil-pairing component label `a ↦ a * p`. -/
def componentShiftOp (p : A) (T : Module.End K V) : Module.End K (A → V) where
  toFun f a := T (f (a * p))
  map_add' f g := by ext a; simp
  map_smul' c f := by ext a; simp

/-- **Theorem 5.3(1) Twisting Commutation:** `T_p ∘ T_χ = χ(p)⁻¹ • (T_χ ∘ T_p)` (and with
`p⁻¹`-shift, `T_p ∘ T_χ = χ(p) • (T_χ ∘ T_p)`). -/
theorem componentShiftOp_comp_twistMulOp (χ : A →* Kˣ) (p : A) (T : Module.End K V) :
    (componentShiftOp p T).comp (twistMulOp χ) =
      (((χ p)⁻¹ : Kˣ) : K) • ((twistMulOp χ).comp (componentShiftOp p T)) := by
  ext f a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, componentShiftOp, twistMulOp,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Units.smul_def, map_smul, map_mul,
    mul_inv, Units.val_mul, smul_smul]
  rw [mul_comm]

/-- `twistMulOp χ` is invertible with explicit inverse `twistMulOp χ⁻¹`. -/
theorem twistMulOp_inv (χ : A →* Kˣ) :
    (twistMulOp (V := V) χ).comp (twistMulOp (V := V) χ⁻¹) = LinearMap.id ∧
    (twistMulOp (V := V) χ⁻¹).comp (twistMulOp (V := V) χ) = LinearMap.id := by
  constructor <;>
  · ext f a
    simp [twistMulOp, Units.smul_def, smul_smul]

/-- **Theorem 5.3(1) Eigensystem Twist:** If `v` is an eigenvector of `T_p` with eigenvalue `a_p`,
then `T_χ(v)` is an eigenvector of `T_p` with eigenvalue `χ(p)⁻¹ * a_p`. -/
theorem twistMulOp_maps_eigenvector (χ : A →* Kˣ) (p : A) (T : Module.End K V)
    (a_p : K) (v : A → V) (hv : componentShiftOp p T v = a_p • v) :
    componentShiftOp p T (twistMulOp χ v) = ((((χ p)⁻¹ : Kˣ) : K) * a_p) • (twistMulOp χ v) := by
  have h := congrArg (fun L => L v) (componentShiftOp_comp_twistMulOp (V := V) χ p T)
  simpa [LinearMap.comp_apply, hv, map_smul, smul_smul] using h

/-- Positive-character specialization (`e = 1`, manuscript lines 403–405): shifting support
forward by `p` (via `componentShiftOp p⁻¹ T`) satisfies `T_p ∘ T_χ = χ(p) • (T_χ ∘ T_p)`
and maps `a_p`-eigenvectors to `χ(p) * a_p`-eigenvectors. -/
theorem componentShiftOp_inv_comp_twistMulOp (χ : A →* Kˣ) (p : A) (T : Module.End K V) :
    (componentShiftOp p⁻¹ T).comp (twistMulOp χ) =
      ((χ p : Kˣ) : K) • ((twistMulOp χ).comp (componentShiftOp p⁻¹ T)) := by
  simpa [map_inv, inv_inv] using componentShiftOp_comp_twistMulOp (V := V) χ p⁻¹ T

theorem twistMulOp_maps_eigenvector_inv (χ : A →* Kˣ) (p : A) (T : Module.End K V)
    (a_p : K) (v : A → V) (hv : componentShiftOp p⁻¹ T v = a_p • v) :
    componentShiftOp p⁻¹ T (twistMulOp χ v) = (((χ p : Kˣ) : K) * a_p) • (twistMulOp χ v) := by
  simpa [map_inv, inv_inv] using twistMulOp_maps_eigenvector χ p⁻¹ T a_p v hv

end ComponentTwistOperator

end NonPeriods

end
