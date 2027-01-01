/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistortion
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropermove
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit

/-! # Uniform distortion on the full regular carrier -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- Transfer to any realization of the original regular locus with
the given tensor pullback and the identified terminal regular open. -/
def nativeDiscPointDistLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ U] [T2Space U] [SigmaCompactSpace U] [ConnectedSpace U]
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (W : TopologicalSpace.Opens U) [Nonempty W] [PreconnectedSpace W] (T : ℝ)
    (q : U → N) : Prop :=
  ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    (j : U → V) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (Z : TopologicalSpace.Opens V) (d : W ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Z)
    (k : SmoothRiemannianMetric 𝓘(ℝ, F) Z) (Q : V → N),
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j →
    nativeDiscPointTransport j h g → nativeDiscPointProperMove j g h T →
    (∀ x, (d x).val = j x.val) → nativeDiscPointMetricLimit h T Z k →
    Continuous Q → (∀ x, Q (j x) = q x) →
    let : PreconnectedSpace Z := d.surjective.denseRange.preconnectedSpace d.continuous
    let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Z := k.toPseudoMetricSpace
    ∀ e : Completion Z ≃ₜ N, (∀ x : W, e (d x) = q x.val) →
    let : CompactSpace (Completion Z) := e.symm.compactSpace
    let : Nonempty (Completion Z) :=
      Nonempty.map (fun x : W => (d x : Completion Z)) inferInstance
    nativeDiscPointDistortion h T (e.symm ∘ Q)

universe uLift

/-- A single open at the terminal time and one projective representation
control all late proper completions of any compatible full carrier. -/
def nativeDiscMarkingPointdistmoveContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [ConnectedSpace U] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (W : TopologicalSpace.Opens U) [Nonempty W] [PreconnectedSpace W]
    (k : SmoothRiemannianMetric 𝓘(ℝ, F) W) (T L : ℝ)
    {A N : Type*} [MetricSpace A] [TopologicalSpace N] [CompactSpace N]
    (H : A ≃ₜ N) (P : U → A) (q : U → N),
    0 < T → nativeTerminalMetricLimit flow T W k →
    (∀ x, H (P x) = q x) →
    (∀ᶠ t in 𝓝[<] T, ∀ x y, edist (P x) (P y) ≤
      ENNReal.ofReal L * riemannianEDistOf (flow.family.metric t) x y) →
    (∀ x y : W, Tendsto (fun t => riemannianEDistOf (flow.family.metric t) x.val y.val)
      (𝓝[<] T) (𝓝 (riemannianEDistOf k x y))) →
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace W := k.toPseudoMetricSpace
    let X := Completion W
    let G := range (fun x : W => (x : X))
    ∀ [CompactSpace X], ∀ l : G → W, (∀ z : G, (l z : X) = z.val) →
      nativeCommonHeatNets flow G (fun z => (l z).val) T →
      nativeDiscPointDistLift.{_, _, _, uLift} flow.family.metric W T q

open private mixed_diagonal from RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit
open private distortion_peak from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistortion

private lemma lift_tensor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (W : TopologicalSpace.Opens U) (k : SmoothRiemannianMetric 𝓘(ℝ, F) W) (T : ℝ)
    (j : U → V) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (Z : TopologicalSpace.Opens V) (d : W ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Z)
    (k' : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    (hT : nativeTerminalMetricLimit flow T W k)
    (hj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j)
    (htr : nativeDiscPointTransport j h flow.family.metric)
    (hd : ∀ x, (d x).val = j x.val) (hk : nativeDiscPointMetricLimit h T Z k') :
    nativeDiscPointIsometry k k' d := by
  intro x v w
  let A := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) d x
  have he (t) :
      nativeDiscPointIsometry ((flow.family.metric t).restrictOpen W) ((h t).restrictOpen Z) d := by
    intro y a b
    let f := (Subtype.val : Z → V) ∘ d
    have hf : f = j ∘ (Subtype.val : W → U) := funext hd
    have hleft : (flow.family.metric t).inner y.val a b =
        (h t).inner (f y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y a)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y b) := by
      rw [hf, mfderiv_comp y (hj.mdifferentiableAt (by decide))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)),
        mfderiv_subtype_val]
      exact htr t y.val a b
    unfold f at hleft
    rw [mfderiv_comp y (contMDiff_subtype_val.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)) (d.contMDiff.mdifferentiableAt (by decide)),
      mfderiv_subtype_val] at hleft
    exact hleft
  have diag (a : TangentSpace 𝓘(ℝ, F) x) :
      k.inner x a a = k'.inner (d x) (A a) (A a) := by
    refine tendsto_nhds_unique (mixed_diagonal flow W k hT x a) ?_
    apply (hk (d x) (A a) (A a)).congr'
    exact Eventually.of_forall fun t => (he t x a a).symm
  have hsum := diag (v + w)
  rw [map_add A, map_add (k.inner x), _root_.add_apply, map_add, map_add,
    map_add (k'.inner (d x)), _root_.add_apply, map_add, map_add,
    k.symm x w v, k'.symm (d x) (A w) (A v)] at hsum
  change k.inner x v w = k'.inner (d x) (A v) (A w)
  linarith only [hsum, diag v, diag w]

private lemma lift_bound {U V X Z : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    [MetricSpace X] [MetricSpace Z] (j : U → V) (p : V → Z)
    (f : Completion U ≃ᵢ Completion V) (r : X ≃ᵢ Z) (m : Completion U → X)
    (hd : DenseRange j) (hp : Continuous p) (hf : ∀ x : U, f x = (j x : Completion V))
    (hm : Continuous m) (hs : Function.Surjective m)
    (he : ∀ x : U, m x = r.symm (p (j x))) (ε : ℝ)
    (hb : ∀ x y, |dist x y - dist (m x) (m y)| < ε) :
    ∃ u : Completion V → Z, Continuous u ∧ (∀ y : V, u y = p y) ∧ Function.Surjective u ∧
      (∀ v : Completion V → Z, Continuous v → (∀ y : V, v y = p y) → v = u) ∧
      ∀ x y, |dist x y - dist (u x) (u y)| < ε := by
  let u := r ∘ m ∘ f.symm
  have hc : Continuous u := r.continuous.comp (hm.comp f.symm.continuous)
  have ht : (fun y : V => u y) = p := by
    apply hd.equalizer (hc.comp (Completion.continuous_coe V)) hp
    funext x
    change r (m (f.symm (j x : Completion V))) = p (j x)
    rw [← hf, f.symm_apply_apply, he, r.apply_symm_apply]
  refine ⟨u, hc, fun y => congrFun ht y, r.surjective.comp (hs.comp f.symm.surjective), ?_, ?_⟩
  · intro v hv hv'
    exact Completion.denseRange_coe.equalizer hv hc ((funext hv').trans ht.symm)
  intro x y
  simpa only [u, Function.comp_apply, r.dist_eq, f.symm.dist_eq] using hb (f.symm x) (f.symm y)

/-- The pullback on the terminal open follows by testing both limits in
the same tangent slots. Transport the unique continuous markings along
the proper isometries, then take the maximum on the full completion. -/
theorem native_disc_marking_pointdistmove :
    nativeDiscMarkingPointdistmoveContract := by
  intro F _ _ _ U _ _ _ _ _ _ D flow W _ _ k T L A N _ _ _ H P q
    hT hm hq hb hlim lo pm X G hc l hl hn
    V _ _ _ _ _ _ j h Z d k' Q hj htr hmove hd hk hQ hq' pz lz mz e he cz nz
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) W.isOpen)
  let : SigmaCompactSpace Z := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Z.isOpen)
  have ht := lift_tensor flow W k T j h Z d k' hm hj htr hd hk
  have hprin : nativeDiscPrincipalRange F (range d) := by
    intro p c z _
    exact ⟨univ, univ_mem, fun _ _ _ => ⟨fun _ => 1, one_ne_zero,
      fun w _ => ⟨differentiableAt_const _, fun _ => d.surjective (c.symm w)⟩⟩⟩
  obtain ⟨_, _, _, _, r, hr, _⟩ :=
    native_disc_marking_restore k k' d d.isLocalDiffeomorph d.injective hprin ht
  let : Nonempty X := Nonempty.map (fun x : W => (x : Completion W)) inferInstance
  let R := (r.toHomeomorph.trans e).trans H.symm
  have hmatch (z : G) : P (l z).val = R z.val := by
    apply H.injective
    rw [hq]
    change _ = H (H.symm (e (r z.val)))
    rw [H.apply_symm_apply, ← hl z, hr, he]
  have hd' (x y : G) :
      Tendsto (fun t => riemannianEDistOf (flow.family.metric t) (l x).val (l y).val)
        (𝓝[<] T) (𝓝 (edist x.val y.val)) := by
    have hxy : edist x.val y.val = riemannianEDistOf k (l x) (l y) := by
      rw [← hl x, ← hl y, Completion.edist_eq]
      rfl
    rw [hxy]
    exact hlim _ _
  have hdist := native_disc_marking_pointdistortion flow G (fun z => (l z).val) T L R P
    Completion.denseRange_coe hn hmatch hb hd'
  intro ε hε
  filter_upwards [hdist ε hε, Ioo_mem_nhdsLT hT] with t hresult ht'
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace U := (flow.family.metric t).toPseudoMetricSpace
  let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
  let : Nonempty (Completion V) := Nonempty.map (fun x : V => (x : Completion V)) inferInstance
  obtain ⟨_, hdense, _, f, ⟨hf, _⟩, _⟩ := hmove.2 t ht'
  obtain ⟨hcu, m, hmc, htrace, hsur, _, _, herr, hub, _⟩ := hresult
  have hcompat (x : U) : m x = r.symm ((e.symm ∘ Q) (j x)) := by
    simp only [htrace, Function.comp_apply, hq', ← hq]
    rfl
  obtain ⟨u, hu, hu', hsu, huniq, hu''⟩ := lift_bound j (e.symm ∘ Q) f r m hdense
    (e.symm.continuous.comp hQ) hf hmc hsur hcompat ε (fun x y => (hub x y).trans_lt herr)
  have hcompact : CompactSpace (Completion V) := f.toHomeomorph.compactSpace
  exact ⟨hcompact, u, hu, hu', hsu, huniq, distortion_peak u hu hsu ε hu''⟩

end DifferentialGeometry.PDE.RicciFlow
end
