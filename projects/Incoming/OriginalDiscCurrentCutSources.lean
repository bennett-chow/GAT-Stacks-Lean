/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurrentCut
import OriginalDiscCurrentMetricSources

/-! # Bounded smooth approximants on the full resolution -/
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

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

/-- The actual proper potential admits bounded smooth
approximations on the entire resolution, constant near
the exceptional set and in the prescribed time class. -/
def nativeDiscIsoCurrentCutContract : Prop :=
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
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y), CanonicalKahlerPotential.IsKahler h →
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) →
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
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
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ : Form E Ω 2) (W₀ : Y → ℝ)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      B₀ + T • χ = B₁ → Continuous W₀ → (∀ y, 0 < W₀ y) →
      let W := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
      let L := fun x z => logDensityE (h.restrictOpen Ω) x z +
        Real.log (W ((extChartAt 𝓘(ℝ, E) x).symm z))
      (∀ (x : Ω) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, E) x x) u w) →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) →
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
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo 0 T,
        let θ := C₀ + (t / T) • (C₁ - C₀)
        IsClosedReal11 θ ∧ IsSemipositive11 θ ∧
        ∃ (d : ℝ) (U : ℝ → C^∞⟮𝓘(ℝ, E), Y; ℝ⟯), d ∈ Icc (B + 1) (B + 2) ∧
          (∀ a ∈ Ioc (0 : ℝ) 1, tsupport ⇑(U a) ⊆ Ω ∧
            (∀ y, |U a y - d| ≤ B + 2) ∧
            IsSemipositive11 (θ + manifoldDdc J (U a) (U a).contMDiff)) ∧
          ∀ x : Ω, Tendsto (fun a => U a x - d) (𝓝[>] 0) (𝓝 (f t x))

open private dense_sign from OriginalDiscSourceInverseSources
open private regular_dense_at from OriginalDiscVerticalLeviSources
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private closed_add closed_smul ddc_closed
  from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open DifferentialGeometry.DifferentialForm (pullback pullback_add pullback_smul)
open ComplexManifold.LocalPotentialEnergyConvergence (manifoldDdc_pullback_subtypeVal)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y]
local notation "II" => 𝓘(ℝ, E)

omit [FiniteDimensional ℂ E] [T2Space Y] in
private lemma lift_sign (Ω : TopologicalSpace.Opens Y)
    (hd : ∀ q, ∃ᶠ y in 𝓝 q, y ∈ Ω) (A : Form E Y 2) (ha : IsClosedReal11 A)
    (h : ∀ x : Ω, ∀ v : TangentSpace II x,
      0 ≤ pullback (Subtype.val : Ω → Y) contMDiff_subtype_val A x ![v, J x v]) :
    IsSemipositive11 A := by
  refine dense_sign Ω hd A ha ?_
  intro y hy v
  let x : Ω := ⟨y, hy⟩
  have he := open_pair Ω A x v (J x v)
  refine (h x v).trans_eq (he.trans ?_)
  exact congrArg (fun w : TangentSpace II y => A y ![v, w])
    (HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x v)

private lemma lift_cut (Ω : TopologicalSpace.Opens Y)
    (hd : ∀ q, ∃ᶠ y in 𝓝 q, y ∈ Ω) (A : Form E Y 2) (ha : IsClosedReal11 A)
    (f : C^∞⟮II, Ω; ℝ⟯) (hf : HasCompactSupport ⇑f)
    (hs : ∀ x : Ω, ∀ v : TangentSpace II x,
      0 ≤ (pullback (Subtype.val : Ω → Y) contMDiff_subtype_val A +
        manifoldDdc J f f.contMDiff) x ![v, J x v]) :
    ∃ w : C^∞⟮II, Y; ℝ⟯, tsupport ⇑w ⊆ Ω ∧ (∀ x : Ω, w x = f x) ∧
      IsSemipositive11 (A + manifoldDdc J w w.contMDiff) := by
  let i := (Subtype.val : Ω → Y)
  let w : C^∞⟮II, Y; ℝ⟯ := ⟨i.extend ⇑f 0, ContMDiff.extend_zero hf f.contMDiff⟩
  have he (x : Ω) : w x = f x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨w, ?_, he, lift_sign Ω hd _ (closed_add _ _ ha (ddc_closed w)) ?_⟩
  · change tsupport (i.extend ⇑f 0) ⊆ Ω
    rw [hf.tsupport_extend_zero continuous_subtype_val Subtype.val_injective]
    rintro y ⟨x, _, rfl⟩
    exact x.property
  let z : C^∞⟮II, Ω; ℝ⟯ := ⟨⇑w ∘ i, w.contMDiff.comp contMDiff_subtype_val⟩
  have hz : z = f := by ext x; exact he x
  have hr : pullback i contMDiff_subtype_val (manifoldDdc J w w.contMDiff) =
      manifoldDdc J f f.contMDiff := by
    rw [manifoldDdc_pullback_subtypeVal]
    change manifoldDdc J z z.contMDiff = _
    rw [hz]
  rw [pullback_add, hr]
  exact hs

end

/-- Use the proper clock pole, then extend the compact cutoff
by zero. Its sign extends by continuity from the dense locus. -/
theorem native_disc_iso_current_cut : nativeDiscIsoCurrentCutContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq
  obtain ⟨_, path, hend', _, _, ⟨C, hC, hbound⟩, _⟩ :=
    native_disc_iso_action 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq
  have hden (q : Y) : ∃ᶠ y in 𝓝 q, y ∈ Ω := by
    obtain ⟨_, ho, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
      hm.1 hD hΩ hcap hloc
    obtain ⟨d, hd, hz, _, _, I₀, j₀, _, hax⟩ := haxis q
    exact regular_dense_at r Ω ho (fun l => (hr l).continuous) n q d hd hz I₀ j₀ hax
  have hstart (y : Ω) (u : TangentSpace 𝓘(ℝ, E) y) : 0 ≤ B₀ y ![u, J y u] := by
    let p := y.val
    let x := c p p
    have hz := (hu p).2.2.2
    have hxs : x ∈ (S p).target := (c p).map_subtype_source (s := Ω) hn (x := y) (hu p).1
    have hy : (S p).symm x = y := by
      apply (S p).left_inv (x := y)
      rw [show (S p).source = Subtype.val ⁻¹' (c p).source from (c p).subtypeRestr_source hn]
      exact (hu p).1
    have hψ : ContDiffAt ℂ ∞ (ψ p) x := contDiffAt_pi.mpr fun l => (hZ p x hz).2.2 l
    have hlev := (native_disc_pullback (ψ p) (P p) x (hψ.of_le (by simp))
      (hpot p x hz).2.1).2
    have hm' := (native_disc_pullback_metric (h.restrictOpen Ω) (S p)
      (native_disc_restricted_frames h Ω hn (c p) (hc p).1).1).1
    suffices h : ∀ w : TangentSpace 𝓘(ℝ, E) ((S p).symm x),
        0 ≤ B₀ ((S p).symm x) ![w, J ((S p).symm x) w] by
      rw [hy] at h
      exact h u
    intro w
    have hex : ∃ z : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm x z = w :=
      (hm'.symm.mfderiv_bijective hxs).2 w
    obtain ⟨z, rfl⟩ := hex
    rw [← (hq p x ⟨hz, hxs⟩).2.1 z, hlev z]
    by_cases he : fderiv ℂ (ψ p) x z = 0
    · simp [he, nativeDiscLevi]
    exact (hpa p _ he).le
  refine ⟨C, hC, ?_⟩
  intro t ht' θ
  have hT := ht.1.trans ht.2
  have hθ : θ = (1 - t / T) • C₀ + (t / T) • C₁ := by dsimp only [θ]; module
  have hcl : IsClosedReal11 θ := by
    rw [hθ]
    exact closed_add _ _ (closed_smul _ _ h₀) (closed_smul _ _ h₁)
  let i₀ := (Subtype.val : Ω → Y)
  have hres : pullback i₀ contMDiff_subtype_val θ = B₀ + t • χ := by
    rw [hθ, pullback_add, pullback_smul, pullback_smul]
    change (1 - t / T) • B₀ + (t / T) • B₁ = _
    rw [← hend, smul_add, smul_smul, div_mul_cancel₀ _ hT.ne']
    module
  have hpos (x : Ω) (v : TangentSpace 𝓘(ℝ, E) x) :
      0 ≤ (B₀ + t • χ) x ![v, J x v] := by
    have hh := hend' x v
    change 0 ≤ B₀ x ![v, J x v] + T * χ x ![v, J x v] at hh
    change 0 ≤ B₀ x ![v, J x v] + t * χ x ![v, J x v]
    apply nonneg_of_mul_nonneg_right _ hT
    linarith only [mul_nonneg (sub_nonneg.mpr ht'.2.le) (hstart x v), mul_nonneg ht'.1.le hh]
  refine ⟨hcl, lift_sign Ω hden θ hcl (by rw [hres]; exact hpos), ?_⟩
  obtain ⟨l', hk, hl, hp⟩ := path.2.2.2.2.2 t ht'
  have hf' : ∀ x v, 0 ≤ (B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff) x
      ![v, J x v] := by
    rw [← (hg t ht').2.1]
    exact (hermitian_reference (g t) (hg t ht').1.1).2
  obtain ⟨d, V, hd', hb', htend⟩ :=
    native_disc_current_cut (h.restrictOpen Ω) (kahler_open h hh Ω)
      (B₀ + t • χ) (f t) l' C hC (hbound t ht') hl hk hpos hf' hp
  have hchoose (a : ℝ) : ∃ w : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯, a ∈ Ioc (0 : ℝ) 1 →
      tsupport ⇑w ⊆ Ω ∧ (∀ x : Ω, w x = V a x) ∧
        IsSemipositive11 (θ + manifoldDdc J w w.contMDiff) := by
    by_cases ha : a ∈ Ioc (0 : ℝ) 1
    · obtain ⟨w, hw⟩ := lift_cut Ω hden θ hcl (V a) (hb' a ha).1
        (by rw [hres]; exact (hb' a ha).2.2)
      exact ⟨w, fun _ => hw⟩
    exact ⟨0, fun ha' => (ha ha').elim⟩
  choose F hF using hchoose
  refine ⟨d, F, hd', ?_, ?_⟩
  · intro a ha
    obtain ⟨hs, he, hsgn⟩ := hF a ha
    refine ⟨hs, ?_, hsgn⟩
    intro y
    by_cases hy : y ∈ Ω
    · let x : Ω := ⟨y, hy⟩
      change |F a x - d| ≤ C + 2
      rw [he x]
      exact (hb' a ha).2.1 x
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hs h')), zero_sub, abs_neg,
      abs_of_nonneg (by linarith only [hC, hd'.1] : 0 ≤ d)]
    exact hd'.2
  intro x
  apply (htend x).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  rw [(hF a ha).2.1 x]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_current_cut))

end DifferentialGeometry.PDE.RicciFlow
end
