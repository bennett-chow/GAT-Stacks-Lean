/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVerticalLevi
import OriginalDiscNullDescentSources

/-! # Physical bounds without a projected center pairing hypothesis -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

/-- Use the ordinary source standard opens. No chart
projection rank, kernel test or bilinear lift is assumed.
The endpoint pullback equalities are only needed on Ω. -/
def nativeDiscVerticalActionContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
      ∀ O : X.Opens, Nonempty O → IsIso (p₀ ∣_ O) →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
      (D₀ : δ → M.Opens), nativeDiscLocalValues m ε →
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y l, r y l ≤ 1) →
      (∀ y l, ∃ (V : M.Opens) (s : Γ(M, V)) (u : Y → ℝ),
        m y ∈ V ∧ ContinuousAt u y ∧ 0 < u y ∧
        (∀ t ∈ V, t ∈ D₀ l ↔ t ∈ M.basicOpen s) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ V,
          r x l = u x * ‖ε x (M.presheaf.germ V (m x) hx s)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y), CanonicalKahlerPotential.IsKahler h →
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) →
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      IsSemipositive11 C₀ → IsSemipositive11 C₁ →
      (∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) (x : Y), u ≠ 0 → 0 < C₀ x ![u, J (x : Y) u]) →
      (∀ p, ∃ b : OpenPartialHomeomorph Y (Model (n + 2)),
        p ∈ b.source ∧ b p = 0 ∧
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ b b.source ∧
        ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ b.symm b.target ∧
        ∃ (J₀ : Finset δ) (k : δ → Fin (n + 2)),
          Set.InjOn k (J₀ : Set δ) ∧ nativeDiscAxisGerms r p b J₀ k) →
      ∀ b : ℂ →+* Γ(X, ⊤),
      (∀ y a, ε y (M.presheaf.germ (p₀ ⁻¹ᵁ ⊤) (m y) (by simp) (p₀.app ⊤ (b a))) = a) →
      (∀ l : β, let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v l)
        Nonempty V → IsNoetherianRing Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) ∧
        ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑(n + 2)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {I : RealTimeInterval} (flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (χ : Form E Ω 2)
        (W₀ : Y → ℝ) (T C : ℝ),
      let g := flow.family.metric
      IsSolutionOn flow → Ioo 0 T ⊆ I.regular → 0 < T → B₀ + T • χ = B₁ →
      Continuous W₀ → (∀ y, 0 < W₀ y) → 0 ≤ C →
      ContinuousOn (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Ω => ν p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ C) →
      (∀ s b : ℝ, 0 < s → s ≤ b → b < T →
        ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Icc s b, ∀ x, |ν t x| ≤ V) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
          (W₀ x * ∏ i, r x i ^ (α i)))) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
        (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
        let t := fun y => (c p).symm y
        let ξ := fun y (hy : m (t y) ∈ V) l =>
          ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
        DifferentiableAt ℂ F (ξ z hV) ∧
          ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
      let S := fun p => (c p).subtypeRestr hn
      let R := fun p z =>
        let x := (c p).symm z
        let H := pullbackMetricCoefficients h (c p).symm z
        let D' := Matrix.of (fun i j => H (e p i) (e p j))
        Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
      (∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        let L := fun y => 2 * Real.log (R p y)
        ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)]) ∧
        (∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L z w)) →
      ∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (K : ℝ), (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
        0 ≤ K ∧ ∀ a d : ℝ, 0 < a → 0 ≤ d → a + d < T →
        exceptionalSlabBounds flow a d F ∧
        (∫ u, ∫ x, normGradSqFun (g (a + u)) F x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g (a + u)) ∂timeMeasure d) ≤ d * K ∧
        ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a (a + d), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
          let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
          L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
          L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
local notation "II" => 𝓘(ℝ, E)

omit [FiniteDimensional ℂ E] in
private lemma regular_dense_at {δ : Type*} [Fintype δ] (r : Y → δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (ho : ∀ x, x ∈ Ω ↔ 0 < ∏ i, r x i)
    (hr : ∀ i, Continuous (fun q => r q i)) (n : ℕ) (p : Y)
    (c : OpenPartialHomeomorph Y (Model (n + 2))) (hp : p ∈ c.source) (hz : c p = 0)
    (I : Finset δ) (j : δ → Fin (n + 2)) (ha : nativeDiscAxisGerms r p c I j) :
    ∃ᶠ q in 𝓝 p, q ∈ Ω := by
  let v : Model (n + 2) := WithLp.toLp 2 (fun _ => (1 : ℂ))
  let z := fun t : ℂ => t • v
  have ht : Tendsto z (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h : Continuous z := continuous_id.smul continuous_const
    simpa only [z, zero_smul] using (h.continuousWithinAt (x := 0) (s := {(0 : ℂ)}ᶜ)).tendsto
  have h0 : (0 : Model (n + 2)) ∈ c.target := hz ▸ c.map_source hp
  have hy : Tendsto (c.symm ∘ z) (𝓝[≠] (0 : ℂ)) (𝓝 p) := by
    have he : c.symm 0 = p := by rw [← hz, c.left_inv hp]
    exact he ▸ ((c.continuousAt_symm h0).tendsto.comp ht)
  have hi (i : δ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < r (c.symm (z t)) i := by
    by_cases h : i ∈ I
    · obtain ⟨u, hu, he⟩ := ha.2 i h
      have hm := he.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hu)
      filter_upwards [ht.eventually he, ht.eventually hm, self_mem_nhdsWithin] with t h₁ h₂ h₃
      rw [h₁.2]
      have hv : coord n (j i) v = 1 := rfl
      have hn : t ≠ 0 := h₃
      exact mul_pos h₂ (pow_pos (norm_pos_iff.mpr (by simp [z, hv, hn])) 2)
    exact hy.eventually ((hr i).continuousAt.eventually (lt_mem_nhds (ha.1 i h)))
  intro h
  obtain ⟨t, ht', hh⟩ := ((hy.eventually h).and (eventually_all.mpr hi)).exists
  exact ht' ((ho _).mpr (Finset.prod_pos fun i _ => hh i))

variable [T2Space Y]
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

private lemma restricted_twist (h : SmoothRiemannianMetric II Y) (Ω : TopologicalSpace.Opens Y)
    (hn : Nonempty Ω) (A : Form E Y 2) (c : OpenPartialHomeomorph Y E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) :
    let S := c.subtypeRestr hn
    let B := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val A
    ∀ z ∈ S.target, ∀ w : E,
      let D := mfderiv II II S.symm z
      let L := mfderiv II II c.symm z
      B (S.symm z) ![D w, J (S.symm z) (D w)] =
        A (c.symm z) ![L w, J (c.symm z) (L w)] := by
  intro S B z hz w D L
  have hs := (native_disc_restricted_frames h Ω hn c hc).1
  have he : (Subtype.val : Ω → Y) ∘ S.symm =ᶠ[𝓝 z] c.symm :=
    (c.subtypeRestr_symm_eqOn hn).symm.eventuallyEq_of_mem (S.open_target.mem_nhds hz)
  have hd := (native_disc_pullback_metric (h.restrictOpen Ω) S hs).1
  have hd' := mfderiv_comp z (hasMFDerivAt_subtype_val (I := II) Ω (S.symm z)).mdifferentiableAt
    (hd.mdifferentiableAt_symm hz)
  have hh : (D : E →L[ℝ] E) = L := by
    rw [he.mfderiv_eq, mfderiv_subtype_val] at hd'
    exact hd'.symm
  unfold B
  rw [open_pair, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω (S.symm z)]
  change A (S.symm z : Y) ![(D : E →L[ℝ] E) w, J (S.symm z : Y) ((D : E →L[ℝ] E) w)] = _
  rw [hh, show (S.symm z : Y) = c.symm z from he.eq_of_nhds]
  rfl

end

/-- Use the actual standard coordinates, including at deleted
centers. Both endpoint identities are only read on the open. -/
theorem native_disc_vertical_action : nativeDiscVerticalActionContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ hs₀ hs₁ hp haxis b hbase hproj B₀ B₁ I flow f ν χ W₀ T C g hsol hreg hT hend
    hW₀ hWpos hC hf hν hd hb hvb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq
  refine native_disc_null_action 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO
    m ε r α Ω D₀ hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ hs₀ hs₁ hp haxis b hbase ?_
    flow f ν χ W₀ T C hsol hreg hT hend hW₀ hWpos hC hf hν hd hb hvb hg 𝒞 v' hv' π i'
    c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq
  have hden (q : Y) : ∃ᶠ y in 𝓝 q, y ∈ Ω := by
    obtain ⟨_, ho, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
      hm.1 hD hΩ hcap hloc
    obtain ⟨d, hd, hz, _, _, I₀, j₀, _, hax⟩ := haxis q
    exact regular_dense_at r Ω ho (fun l => (hr l).continuous) n q d hd hz I₀ j₀ hax
  intro p
  have hcp := (c p).map_source (hu p).1
  have hz := (hu p).2.2.2
  let W := Proj.basicOpen 𝒜 (v (a p))
  let V := i ⁻¹ᵁ W
  have hV : IsAffineOpen V :=
    (Proj.isAffineOpen_basicOpen 𝒜 (v (a p)) (hv (a p)) Nat.one_pos).preimage i
  have hmem : p₀ (m p) ∈ V := by
    have h' : p₀ (m ((c p).symm (c p p))) ∈ V := (hZ p _ hz).1.self_of_nhds
    rwa [(c p).left_inv (hu p).1] at h'
  obtain ⟨hno, hic, ha, hconst, hdim⟩ := hproj (a p) ⟨⟨p₀ (m p), hmem⟩⟩
  let ι := {l : β // l ≠ a p}
  let d := Fintype.card ι
  let f : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let g : (ι → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) f).symm
  let t : Fin d → Γ(X, V) := fun l => i.app W (Proj.awayToSection 𝒜 (v (a p))
    (Away.isLocalizationElem (hv (a p)) (hv (f l))))
  let φ := fun q => g (ψ p (c p q))
  refine ⟨V, hV, hno, hic, ha, d, t, φ, hconst, hdim, ?_⟩
  have hnear := (c p).continuousAt (hu p).1
  filter_upwards [(c p).open_source.eventually_mem (hu p).1,
    hnear.eventually ((hu p).2.1.eventually_mem hz)] with q hqc hqu
  let x := c p q
  have hx : x ∈ (c p).target := (c p).map_source hqc
  have hz' := hZ p x hqu
  have hp' := hpot p x hqu
  obtain ⟨Λ, hΛ⟩ := native_disc_morphism_lift 𝒜 𝒞 v hv v' hv' had p₀ i (π ≫ i')
    (m ∘ (c p).symm) (fun z => ε ((c p).symm z)) x (a p) (o p)
    (hm.1.continuousAt.comp ((c p).continuousAt_symm hx)) hz' hp'.1
  have hψ : ContDiffAt ℂ ∞ (ψ p) x := contDiffAt_pi.mpr fun l => hz'.2.2 l
  have hf : ∃ᶠ y in 𝓝 x, ∀ w : E,
      let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c p).symm y
      nativeDiscLevi (P p ∘ ψ p) y w + nativeDiscLevi (P₁ p ∘ ρ p) y w =
        (C₀ + C₁) ((c p).symm y) ![L w, J ((c p).symm y) (L w)] := by
    intro hbad
    have hcont := (c p).continuousAt hqc
    obtain ⟨y, hy, hyc, hyu, he⟩ := ((hden q).and_eventually
      (((c p).open_source.eventually_mem hqc).and
        ((hcont.eventually ((hu p).2.1.eventually_mem hqu)).and
          (hcont.eventually hbad)))).exists
    have hys : c p y ∈ (S p).target := by
      rw [show (S p).target = _ from (native_disc_restricted_frames h Ω hn _ (hc p).1).2.1]
      refine ⟨(c p).map_source hyc, ?_⟩
      change (c p).symm (c p y) ∈ Ω
      rwa [(c p).left_inv hyc]
    apply he
    intro w
    obtain ⟨_, he₀, he₁, _⟩ := hq p (c p y) ⟨hyu, hys⟩
    exact congrArg₂ (· + ·)
      ((he₀ w).trans (restricted_twist h Ω hn C₀ (c p) (hc p).1 _ hys w))
      ((he₁ w).trans (restricted_twist h Ω hn C₁ (c p) (hc p).1 _ hys w))
  have ht := native_disc_vertical_levi (C₀ + C₁) (c p) x (ψ p) Λ (ρ p) g (P p) (P₁ p)
    (hc p).1 hx hψ (hΛ.self_of_nhds.2.2.of_le (by decide))
    (hΛ.mono fun _ h' => h'.2.1) hp'.2.1 hp'.2.2.1 hf
  have hqx : (c p).symm x = q := (c p).left_inv hqc
  rw [hqx] at ht
  refine ⟨ht.1, ?_, ht.2⟩
  have hvq : p₀ (m ((c p).symm x)) ∈ V := hz'.1.self_of_nhds
  refine ⟨hqx ▸ hvq, ?_⟩
  funext l
  change nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm) (fun z => ε ((c p).symm z))
    (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv (f l))) x = _
  have ha' : (p₀ ≫ i) ((m ∘ (c p).symm) x) ∈ Proj.basicOpen 𝒜 (v (a p)) := hvq
  rw [nativeDiscPatchEval, dite_eq_left ha']
  change ε ((c p).symm x) (M.presheaf.germ (p₀ ⁻¹ᵁ V) (m ((c p).symm x)) hvq
    (p₀.app V (t l))) = _
  exact congrArg (fun y : {y : Y // p₀ (m y) ∈ V} =>
    ε y.val (M.presheaf.germ (p₀ ⁻¹ᵁ V) (m y.val) y.property (p₀.app V (t l))))
    (show (⟨(c p).symm x, hvq⟩ : {y : Y // p₀ (m y) ∈ V}) = ⟨q, hqx ▸ hvq⟩ from
      Subtype.ext hqx)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_vertical_action))

end DifferentialGeometry.PDE.RicciFlow
end
