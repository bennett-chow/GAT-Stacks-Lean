/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalLocalizedJets
import RicciFlow.Analysis.Sobolev.ReferenceChartForcing
import RicciFlow.Analysis.Sobolev.MovingFrameForcingCoefficients
import RicciFlow.Geometry.Manifold.CompactChartFrame
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local

/-! # Actual canonical first-order forcing system: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual scalar PDE sources form a finite smooth first-order system in canonical jets. -/
def nativeCanonicalFirstOrderSystemContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun t => (S.family.metric t).restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ), 0 < a → a < b → b < T →
    ∀ (Ω₀ : Set Eucl) (hΩ₀ : IsOpen Ω₀), ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let hΩ₀c : IsCompact (closure Ω₀) :=
      hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
    let hΩ₀s : closure Ω₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
      hΩ₀Ω.trans (subset_closure.trans hΩs)
    let W := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₀
    let ξs := fun j => (⟨ξ j, hξ j⟩ : C^∞⟮I, V.val; ℝ⟯)
    ∃ hf : Geometry.compactChartFrameContract (I := I) α η,
    ∃ Γ A : Fin (Module.finrank ℝ E) → ℝ →
      compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ i t x, (Γ i t).val x =
        Pro.MovingMass.vecCoefficient (g t) qV x (gradFun qV (ξ i) x)) ∧
      (∀ i t x, (A i t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ i t)).toSection y) x) +
        ricciSharp (g t) x ((Γ i t).val x) +
          metricScalarAt (g t) x • (Γ i t).val x) ∧
    ∃ hm : ∀ i, movingFrameForcingCoefficientContract g D (Γ i) (A i) hf.choose ξs W,
      let aa := fun i t => ((hm i).choose t).choose.choose.choose
      let bb := fun i t => ((hm i).choose t).choose.choose.choose_spec.choose
      ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
        (hb : ∀ i x,
          Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃ J : Fin (Module.finrank ℝ E) →
        List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ v : Fin (Module.finrank ℝ E) → timeL2 (TensorH1Compl qV 0 0) T,
      ∃ f : Fin (Module.finrank ℝ E) →
        timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
        (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2)) ≤ N ∧
        ∀ i,
          HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J i []) (J i) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            (fun y => J i [] (r, y)) =ᵐ[volume.restrict Ω₀]
              fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) (κ y)) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            MemWkp 2 2 (fun y => J i [] (r, y)) Ω₀) ∧
          nativeScalarSpacetimeTesting qV (fun r => g (c - r)) hT (v i) (f i) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
              (scalarH1ToL2 qV (v i r)) =ᵐ[volume.restrict Ω₀] fun y =>
                riemannianVolumeDensity (g (c - r)) qV (κ y) * J i [] (r, y)) ∧
          ∀ᵐ r ∂volume.restrict (Icc a b),
            chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2 (f i r)
              =ᵐ[volume.restrict Ω₀] fun y =>
                (∑ j, J j [] (r, y) * (aa i (c - r) j).val (κ y)) +
                  ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - r) j l).val (κ y)

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private lemma fixed_coordinate_forcing (q g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M))
    (V : Fin (Module.finrank ℝ E) → Core (I := I) (M := M))
    (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hc : completedFrameForcingContract g Γ A V ξ W)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hr : referenceChartForcingContract q g Γ A V ξ W hc α hO hOc hOs)
    (hξc : ∀ j, HasCompactSupport (ξ j))
    (L : Fin (Module.finrank ℝ E) → (TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0))
    (hL : ∀ j, coordinateH1Realization q (ξ j) (L j))
    {C K : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hA : VectorConnectionBound q g K) (u : TensorH1Compl q 1 0) :
    let a := hc.choose.choose.choose
    let b := hc.choose.choose.choose_spec.choose
    let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    chartRestrictionLp g α hO.measurableSet hOc hOs 2
      (F (vectorH1MetricEquiv q g hb hA u)) =ᵐ[volume.restrict O] fun y =>
        (∑ j, chartRestrictionLp q α hO.measurableSet hOc hOs 2
          (scalarH1ToL2 q (L j u)) y * (a j).val (κ y)) +
          ∑ j, ∑ l, scalarChartPartial q α hO hOc hOs l (L j u) y * (b j l).val (κ y) := by
  intro a b F κ
  let L₀ := hr.exists.choose
  have hL₀ : ∀ j, coordinateH1Realization q (ξ j) (L₀ j) := hr.exists.choose_spec.1
  have he : L₀ = L := by
    funext j
    have huniq := (coordinate_h1_metric_transport q q (ξ j) (hξc j)).1
    exact huniq.unique (hL₀ j) (hL j)
  have hh := hr.exists.choose_spec.2 C K hb hA u
  change chartRestrictionLp g α hO.measurableSet hOc hOs 2
    (F (vectorH1MetricEquiv q g hb hA u)) =ᵐ[volume.restrict O] fun y =>
      (∑ j, chartRestrictionLp q α hO.measurableSet hOc hOs 2
        (scalarH1ToL2 q (L₀ j u)) y * (a j).val (κ y)) +
        ∑ j, ∑ l, scalarChartPartial q α hO hOc hOs l (L₀ j u) y * (b j l).val (κ y) at hh
  rwa [he] at hh

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma coframe_geometry (q : SmoothRiemannianMetric I M) (α : M)
    {O O₀ : Set Eucl} (hO₀ : IsOpen O₀)
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hcf : nativeCompactCoordinateCoframeContract q α O O₀) :
    let η := hcf.choose
    let ξ := fun j => (⟨Chart.chartPullback I α (fun y : Eucl => η y * y j),
      (hcf.choose_spec.2.2.2.2.1 j).1⟩ : C^∞⟮I, M; ℝ⟯)
    let W := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀
    ∃ hf : Geometry.compactChartFrameContract (I := I) α η,
      IsOpen W ∧ (∀ j, HasCompactSupport (ξ j : M → ℝ)) ∧
      (∀ x ∈ W, ∀ v : TangentSpace I x,
        v = ∑ l, mvfderiv I (ξ l : M → ℝ) x v • (hf.choose l).val x) ∧
      ∀ y ∈ O₀ ∩ Chart.chartTargetEuclid (I := I) α,
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ W ∧
        ∀ i, (hf.choose i).val ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
          chartBasisVecFiber (I := I) α i
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  intro η ξ W
  have hs : tsupport η ⊆ Chart.chartTargetEuclid (I := I) α :=
    hcf.choose_spec.2.2.1.trans (subset_closure.trans hOs)
  have hf := Geometry.compact_chart_frame α η hcf.choose_spec.1 hcf.choose_spec.2.1 hs
  have hW : IsOpen W :=
    isOpen_extChartAt_preimage' α (hO₀.preimage (toEuclidean (E := E)).continuous)
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hframe (y : Eucl) (hy : y ∈ O₀)
      (hyt : y ∈ Chart.chartTargetEuclid (I := I) α) (i) :
      (hf.choose i).val (κ y) = chartBasisVecFiber (I := I) α i (κ y) := by
    have hηy : η y = 1 := (hcf.choose_spec.2.2.2.1 y (subset_closure hy)).self_of_nhds
    exact (hf.choose_spec.2.2.1 y hyt i).trans (by rw [hηy, one_smul])
  refine ⟨hf, hW, fun j => (hcf.choose_spec.2.2.2.2.1 j).2.1, ?_, ?_⟩
  · intro x hx
    let y := toEuclidean (extChartAt I α x)
    have hy : y ∈ O₀ := hx.2
    have hyt : y ∈ Chart.chartTargetEuclid (I := I) α :=
      ⟨extChartAt I α x, (extChartAt I α).map_source hx.1, rfl⟩
    have hκ : κ y = x := by
      change (extChartAt I α).symm ((toEuclidean (E := E)).symm
        (toEuclidean (extChartAt I α x))) = x
      rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv hx.1]
    have hp : ∀ v : TangentSpace I (κ y),
        v = ∑ l, mvfderiv I (ξ l : M → ℝ) (κ y) v • (hf.choose l).val (κ y) := by
      intro v
      have hh := hcf.choose_spec.2.2.2.2.2.2.2 y hy v
      simp only [inner_gradFun] at hh
      change v = ∑ l, mvfderiv I (ξ l : M → ℝ) (κ y) v • chartBasisVecFiber (I := I) α l (κ y) at hh
      simpa only [hframe y hy hyt] using hh
    exact hκ ▸ hp
  · intro y hy
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rcases hy.2 with ⟨z, hz, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    refine ⟨⟨(extChartAt I α).map_target hyt, ?_⟩, hframe y hy.1 hy.2⟩
    change toEuclidean (extChartAt I α ((extChartAt I α).symm _)) ∈ O₀
    rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    exact hy.1

private lemma smooth_probe_forcing (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (X : Core (I := I) (M := M))
    (V : Fin (Module.finrank ℝ E) → Core (I := I) (M := M))
    (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hW : IsOpen W) (hξ : ∀ j, HasCompactSupport (ξ j))
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) :
    ∃ Γ A : ℝ → Core (I := I) (M := M),
      (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
      (∀ t x, (A t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
        ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
      movingFrameForcingCoefficientContract g D Γ A V ξ W := by
  obtain ⟨Γ, hΓ, _, hΓs, _⟩ := inverse_mass_covariant_regularity q g D hg X
  obtain ⟨A, hA, _, _, _⟩ := compact_moving_vector_generator g D hg Γ hΓs
  exact ⟨Γ, A, hΓ, hA,
    inverse_mass_frame_forcing_coefficients q g D hg X Γ A hΓ hA
      (Module.finrank ℝ E) V ξ W hW hξ hspan⟩

private lemma selected_generator_matches (g q : SmoothRiemannianMetric I M)
    (X Γ Γ₀ A₀ : Core (I := I) (M := M))
    (hΓ : ∀ x, Γ.val x = Pro.MovingMass.vecCoefficient g q x (X.val x))
    (hΓ₀ : ∀ x, Γ₀.val x = Pro.MovingMass.vecCoefficient g q x (X.val x))
    (hA₀ : ∀ x, A₀.val x = -vectorReconstructionAt x
      (Geometry.Connection.rawTensorConnLap g 1 0
        (fun y => (compactTangentTensorEquiv g Γ₀).toSection y) x) +
      ricciSharp g x (Γ₀.val x) + metricScalarAt g x • Γ₀.val x)
    {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) :
    Γ = Γ₀ ∧ (vector_adjoint_compact_generator g hR hS Γ).choose = A₀ := by
  have he : Γ = Γ₀ := by
    ext x
    exact (hΓ x).trans (hΓ₀ x).symm
  refine ⟨he, ?_⟩
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  have hh := (vector_adjoint_compact_generator g hR hS Γ).choose_spec.1.1 x
  exact hh.trans (by rw [he]; exact (hA₀ x).symm)


private lemma forcing_chart_jets (q g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M))
    (V : Fin (Module.finrank ℝ E) → Core (I := I) (M := M))
    (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hc : completedFrameForcingContract g Γ A V ξ W)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hξc : ∀ j, HasCompactSupport (ξ j))
    (hW : ∀ y ∈ O, (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ W)
    (hV : ∀ y ∈ O, ∀ i,
      (V i).val ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (L : Fin (Module.finrank ℝ E) → (TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0))
    (hL : ∀ j, coordinateH1Realization q (ξ j) (L j))
    {C K : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hA : VectorConnectionBound q g K) (u : TensorH1Compl q 1 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hf : f =ᵐ[riemannianVolumeMeasure I M g]
      (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
        (vectorH1MetricEquiv q g hb hA u))
    (U : Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hU : ∀ j, chartRestrictionLp q α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 q (L j u)) =ᵐ[volume.restrict O] U j)
    (hG : ∀ j l, scalarChartPartial q α hO hOc hOs l (L j u) =ᵐ[volume.restrict O] G j l) :
    let a := hc.choose.choose.choose
    let b := hc.choose.choose.choose_spec.choose
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    chartRestrictionLp q α hO.measurableSet hOc hOs 2 f =ᵐ[volume.restrict O] fun y =>
      (∑ j, U j y * (a j).val (κ y)) + ∑ j, ∑ l, G j l y * (b j l).val (κ y) := by
  intro a b κ
  have hr := reference_chart_forcing q g Γ A V ξ W hc α O hO hOc hOs hξc hW hV
  have hh := fixed_coordinate_forcing q g Γ A V ξ W hc α hO hOc hOs hr hξc L hL hb hA u
  have hfchart := ae_chartInverse_of_ae g α hO.measurableSet hOc hOs hf
  have hq := chartRestrictionLp_coeFn q α hO.measurableSet hOc hOs 2 f
  have hg := chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
    ((compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
      (vectorH1MetricEquiv q g hb hA u))
  filter_upwards [hq, hg, hfchart, hh, ae_all_iff.mpr hU,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hG j))] with y hqy hgy hfy hhy hUy hGy
  exact (hqy.trans (hfy.trans hgy.symm)).trans (hhy.trans (by simp only [hUy, hGy]; rfl))


set_option maxHeartbeats 400000 in
-- Retained default-limit failures include the exact DefaultWrapperV10 snapshot.
/-- The actual canonical scalar sources are the smooth first-order system in the same jets. -/
theorem native_canonical_first_order_system {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsc : nativeCanonicalScalarSpacetimeContract S k hT ht)
    (hloc : nativeCanonicalLocalizedJetContract S k hT ht) :
    nativeCanonicalFirstOrderSystemContract S k hT ht := by
  classical
  unfold nativeCanonicalFirstOrderSystemContract
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs
  have hg := (isSolutionOn_restrictOpen S hS V.val).smoothMetric
  have hgeom := coframe_geometry qV α hΩ₀ hΩs hcf
  let hf := hgeom.choose
  have hW : IsOpen W := hgeom.choose_spec.1
  have hξc : ∀ j, HasCompactSupport (ξs j : V.val → ℝ) := hgeom.choose_spec.2.1
  have hspan := hgeom.choose_spec.2.2.1
  have hchart := hgeom.choose_spec.2.2.2
  have hκW (y) (hy : y ∈ Ω₀) : κ y ∈ W :=
    (hchart y ⟨hy, hΩ₀s (subset_closure hy)⟩).1
  have hframe (y) (hy : y ∈ Ω₀) (j) :
      (hf.choose j).val (κ y) = chartBasisVecFiber (I := I) α j (κ y) :=
    (hchart y ⟨hy, hΩ₀s (subset_closure hy)⟩).2 j
  have hs (i : Fin (Module.finrank ℝ E)) := hsc V (ξ i) (hξ i) (hξc i)
  choose Bs hBs hbs X hX F Γs hΓs χ hχ _hχc _hχs hχnear Aχ hAχ haχ Ns hNs hZs using hs
  have hcoeff (i) := smooth_probe_forcing qV g D hg (X i) hf.choose ξs W hW hξc hspan
  let Γ : Fin (Module.finrank ℝ E) → ℝ → Core (I := I) (M := V.val) := fun i => (hcoeff i).choose
  let A : Fin (Module.finrank ℝ E) → ℝ → Core (I := I) (M := V.val) :=
    fun i => (hcoeff i).choose_spec.choose
  have hΓ (i) := (hcoeff i).choose_spec.choose_spec.1
  have hA (i) := (hcoeff i).choose_spec.choose_spec.2.1
  let hm := fun i => (hcoeff i).choose_spec.choose_spec.2.2
  refine ⟨hf, Γ, A, ?_, hA, hm, ?_⟩
  · intro i t x
    exact (hΓ i t x).trans (by rw [hX i x])
  intro aa bb
  have hj := hloc V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
  let B := hj.choose
  let hB : ∀ j, 0 ≤ B j := hj.choose_spec.choose
  let hb : ∀ j x,
      Real.sqrt (qV.inner x (gradFun qV (ξ j) x) (gradFun qV (ξ j) x)) ≤ B j :=
    hj.choose_spec.choose_spec.choose
  let Nj : ℝ := hj.choose_spec.choose_spec.choose_spec.choose
  have hNj : 0 ≤ Nj := hj.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hZj := hj.choose_spec.choose_spec.choose_spec.choose_spec.2
  let L := fun j => (coordinate_h1_metric_transport qV qV (ξs j) (hξc j)).1.exists.choose
  have hL (j) : coordinateH1Realization qV (ξs j) (L j) :=
    (coordinate_h1_metric_transport qV qV (ξs j) (hξc j)).1.exists.choose_spec
  let N := Nj + ∑ i, Ns i
  have hN : 0 ≤ N := add_nonneg hNj (Finset.sum_nonneg fun i _ => hNs i)
  refine ⟨B, hB, hb, N, hN, ?_⟩
  intro Z
  let J := (hZj Z).choose
  have hJn := (hZj Z).choose_spec.1.1
  have hJ := (hZj Z).choose_spec.1.2
  have hlocal := (hZj Z).choose_spec.2
  choose v Y f hnorm₀ hY hv hforceRaw htest using fun i => hZs i Z
  have hnorm (i) : ‖v i‖ ^ 2 + ‖f i‖ ^ 2 ≤ Ns i := by
    have hh := (hnorm₀ i)
    nlinarith only [hh, sq_nonneg ‖Y i‖]
  have htime : volume.restrict (Icc a b) ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  have hclock (r : ℝ) (hr : r ∈ Icc a b) : (pt r : ℝ) = r :=
    congrArg Subtype.val (projIcc_of_mem hT.le (Icc_subset_Icc h0a.le hbT.le hr))
  refine ⟨J, v, f, ?_, ?_⟩
  · calc
      _ = (∑ i, productJetNormSq 1 (J i)) + ∑ i, (‖v i‖ ^ 2 + ‖f i‖ ^ 2) := by
        simp only [← add_assoc, Finset.sum_add_distrib]
      _ ≤ Nj + ∑ i, Ns i := add_le_add hJn (Finset.sum_le_sum fun i _ => hnorm i)
  · intro i
    refine ⟨(hJ i).1, (hJ i).2.1, (hJ i).2.2, ?_, ?_, ?_⟩
    · intro φ hφ hφc hφ0 hφT
      let K := Prod.snd '' tsupport φ
      have hK : IsCompact K := hφc.image continuous_snd
      have hsupp : ∀ r ∈ (univ : Set ℝ), tsupport (fun x => φ (r, x)) ⊆ K := by
        intro r _ x hx
        exact ⟨(r, x), tsupport_comp_subset_preimage φ
          (continuous_const.prodMk continuous_id) hx, rfl⟩
      exact (htest i) univ isOpen_univ φ hφ.contMDiffOn K hK hsupp (subset_univ _)
        hφ0 hφT
    · filter_upwards [ae_mono htime (hv i), (hJ i).2.1,
        ae_restrict_mem measurableSet_Icc] with r hvr hjr hr
      have hh := ae_chartInverse_of_ae qV α hΩ₀.measurableSet hΩ₀c hΩ₀s hvr.1
      have he := vectorL2GradientContraction_bounds_independent qV (ξ i) (hξ i)
        (Bs i) (B i) (hBs i) (hB i) (hbs i) (hb i)
      change vectorL2GradientContraction qV (ξ i) (hξ i) (Bs i) (hBs i) (hbs i) =
        vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i) at he
      filter_upwards [chartRestrictionLp_coeFn qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
        (scalarH1ToL2 qV (v i r)), hh, hjr] with y hry hvy hjy
      refine hry.trans (hvy.trans ?_)
      change riemannianVolumeDensity (g (c - pt r)) qV (κ y) *
        vectorL2GradientContraction qV (ξ i) (hξ i) (Bs i) (hBs i) (hbs i)
          (hc.choose V Z (pt r)) (κ y) = _
      apply congrArg₂ (· * ·)
      · exact congrArg (fun t => riemannianVolumeDensity (g (c - t)) qV (κ y)) (hclock r hr)
      · have heval := congrArg (fun C => C (hc.choose V Z (pt r)) (κ y)) he
        exact heval.trans hjy.symm
    · have hident (j) := hlocal i (X i) (hX i) (χ i) (hχ i) (hχnear i)
        (Aχ i) (hAχ i) (haχ i) (Y i) (hY i) j (L j) (hL j)
      have hvalues := ae_all_iff.mpr (fun j => (hident j).1)
      have hpartials := ae_all_iff.mpr (fun j => ae_all_iff.mpr ((hident j).2))
      filter_upwards [ae_mono htime (hforceRaw i), hvalues, hpartials,
        ae_restrict_mem measurableSet_Icc] with r hfr hval hder hr
      have hmatch := selected_generator_matches (g (pr r)) qV (X i)
        (Γs i (pt r)) (Γ i (pr r)) (A i (pr r)) (hΓs i (pt r)) (hΓ i (pr r))
          (hA i (pr r)) ((F i).ricciBound (pr r) (pr r).property)
            ((F i).scalarBound (pr r) (pr r).property)
      have hforce : f i r =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
          (compact_vector_first_order_forcing (g (pr r)) (Γ i (pr r))
            (A i (pr r))).choose_spec.2.choose
            (vectorH1MetricEquiv qV (g (pr r)) ((F i).metricBound (pr r) (pr r).property)
              ((F i).connectionBound (pr r) (pr r).property) (Y i r)) := by
        have heF := congrArg₂ (fun (G B : Core (I := I) (M := V.val)) =>
          (compact_vector_first_order_forcing (g (pr r)) G B).choose_spec.2.choose)
          hmatch.1 hmatch.2
        refine Filter.EventuallyEq.trans hfr.2 (Filter.Eventually.of_forall fun x => ?_)
        exact congrArg (fun C => C
          (vectorH1MetricEquiv qV (g (pr r)) ((F i).metricBound (pr r) (pr r).property)
            ((F i).connectionBound (pr r) (pr r).property) (Y i r)) x) heF
      have hh := forcing_chart_jets qV (g (pr r)) (Γ i (pr r)) (A i (pr r))
        hf.choose ξs W ((hm i).choose (pr r)) α hΩ₀ hΩ₀c hΩ₀s hξc hκW hframe L hL
        ((F i).metricBound (pr r) (pr r).property)
        ((F i).connectionBound (pr r) (pr r).property) (Y i r) (f i r) hforce
        (fun j y => J j [] (r, y)) (fun j l y => J j [some l] (r, y)) hval hder
      change chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2 (f i r)
        =ᵐ[volume.restrict Ω₀] fun y =>
          (∑ j, J j [] (r, y) * (aa i (c - pt r) j).val (κ y)) +
            ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - pt r) j l).val (κ y) at hh
      refine Filter.EventuallyEq.trans hh (Filter.Eventually.of_forall fun y => ?_)
      exact congrArg (fun t =>
        (∑ j, J j [] (r, y) * (aa i (c - t) j).val (κ y)) +
          ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - t) j l).val (κ y)) (hclock r hr)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
