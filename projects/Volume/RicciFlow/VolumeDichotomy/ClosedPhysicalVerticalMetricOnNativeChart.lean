/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalMetricFromSuspendedFlowGerm
import RicciFlow.VolumeDichotomy.ClosedPhysicalCharacteristicFlowOnNativeChart
import RicciFlow.VolumeDichotomy.ClosedSpatialChartTangentMetric

/-! # Both signs of the local physical metric scaling in a prescribed regular chart -/
noncomputable section
open Set Filter Function Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry.Operator Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

local notation "patchModel" d:max => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
local notation "nativeSpace" => CoveredRegularSpacetime

/-- Signed spatial scaling in the chart gives a two-sided germ of the same scaling
for every pair of vertical tangent vectors at its image in the actual spacetime. -/
theorem vertical_metric_germ_on_native_characteristic_chart {I : Set ℝ} {S : MetricFlow.{u} I}
    {H : ℝ≥0} (conc : S.IsHConcentrated H) {A : Set S.RegularChart} {n : ℕ}
    (φ : S.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n) (V : Opens φ.Carrier)
    {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u)
    (band : Ioo l u ⊆ φ.toRegularPartChart.interiorTimeDomain) (f : ℝ → φ.Carrier → ℝ)
    (sf : ∀ q ∈ Ioo a b, ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f q)) :
    letI : IsManifold (coveredSpacetimeModel n) ∞ (nativeSpace S A n) :=
      CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    ∀ (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (nativeSpace S A n))
      (_ : CoveredSpacetime.HasTimeProductMetric G)
      (Z : (p : (nativeSpace S A n)) → TangentSpace (coveredSpacetimeModel n) p)
      (_ : ContMDiff (coveredSpacetimeModel n) (coveredSpacetimeModel n).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (coveredSpacetimeModel n) (nativeSpace S A n))))
      (_ : ∀ p, Z (φ.toCoveredRegularSpacetime hφ hn p) =
        mfderiv (patchModel φ.dim) (coveredSpacetimeModel n)
          (φ.toCoveredRegularSpacetime hφ hn) p (1,-gradientFun (φ.metric p.1) (f p.1) p.2))
      (Y : (p : ℝ × V) → TangentSpace (patchModel φ.dim) p)
      (_ : ContMDiff (patchModel φ.dim) (patchModel φ.dim).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (patchModel φ.dim) (ℝ × V))))
      (_ : ∀ p, (Y p).1 = 1)
      (_ : ∀ q ∈ Icc a b, ∀ x : V, (Y (q,x)).2 =
        -gradientFun ((φ.metric q).restrictOpen V) (fun y : V => f q y.val) x)
      (s : φ.toRegularPartChart.interiorTimeDomain) (_ : (s : ℝ) ∈ Ioo a b) (x : V)
      (_ : ∀ t ∈ Icc a b, ∀ v w : TangentSpace (𝓡 φ.dim) x,
        t-s ∈ maximalIntegralCurveInterval Y ((s : ℝ),x) →
        let ψ (y : V) := (maximalIntegralCurve Y ((s : ℝ),y) (t-s)).2
        ((φ.metric t).restrictOpen V).inner (ψ x) (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) ψ x v)
          (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) ψ x w) =
            ((0-t)/(0-s)) * ((φ.metric s).restrictOpen V).inner x v w),
      let p := φ.toCoveredRegularSpacetime hφ hn (s,x.val)
      ∀ (v w : TangentSpace (coveredSpacetimeModel n) p),
        mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock p v = 0 →
        mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock p w = 0 → ∀ᶠ δ in 𝓝 (0 : ℝ),
          let Ψ (z : (nativeSpace S A n)) := maximalIntegralCurve Z z δ
          G.inner (Ψ p) (mfderiv (coveredSpacetimeModel n) (coveredSpacetimeModel n) Ψ p v)
            (mfderiv (coveredSpacetimeModel n) (coveredSpacetimeModel n) Ψ p w) =
            ((0-((s : ℝ)+δ))/(0-s)) * G.inner p v w := by
  let C := coveredSpacetimeModel n
  let X := CoveredRegularSpacetime S A n
  let χ := φ.toCoveredRegularSpacetime hφ hn
  let g (q : ℝ) := (φ.metric q).restrictOpen V
  intro G hG Z sZ physical Y sY clock velocity s hs x scale p
  let : IsManifold C ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      conc.transitionsTimeIndependent η
  obtain ⟨e,se,charts,box⟩ := physical_characteristic_flow_agrees_with_native_chart_suspension
    conc φ hφ hn V la ab bu band f sf Z (sZ.of_le (by simp)) physical Y sY clock velocity
  let i (q : ℝ) (y : V) := e (q,y)
  have fiber (q : ℝ) (hq : q ∈ Ioo a b) (y : V) (j : V → X)
      (agrees : j = i q) :
      (∀ v : TangentSpace C (j y), mvfderiv C CoveredSpacetime.clock (j y) v = 0 ↔
        ∃ w : TangentSpace (𝓡 φ.dim) y, mfderiv (𝓡 φ.dim) C j y w = v) ∧
      ∀ v w, G.inner (j y) (mfderiv (𝓡 φ.dim) C j y v) (mfderiv (𝓡 φ.dim) C j y w) =
        (g q).inner y v w := by
    let d : φ.toRegularPartChart.interiorTimeDomain := ⟨q,band ⟨la.trans hq.1,hq.2.trans bu⟩⟩
    have same : j = fun z : V => χ (d,z.val) := agrees.trans (funext (charts q hq))
    rw [same]
    exact φ.toRegularPartChart.fixed_time_chart_tangent_isometry compat (mem_image_of_mem _ hφ)
      hn G hG V d y
  have point : i s x = p := charts s hs x
  rw [← point]
  intro v w vv ww
  obtain ⟨v₀,rfl⟩ := ((fiber s hs x _ rfl).1 v).mp vv
  obtain ⟨w₀,rfl⟩ := ((fiber s hs x _ rfl).1 w).mp ww
  obtain ⟨U,d₁,d₂,hU,h0,joint⟩ := box ((s : ℝ),x) hs
  have nearX : ∀ᶠ y : V in 𝓝 x, ((s : ℝ),y) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt (U.isOpen.mem_nhds hU)
  have nearT : ∀ᶠ δ : ℝ in 𝓝 0, (s : ℝ)+δ ∈ Ioo a b := by
    have cont : ContinuousAt (fun δ : ℝ => (s : ℝ)+δ) 0 := continuousAt_const.add continuousAt_id
    exact cont (isOpen_Ioo.mem_nhds (by simpa only [add_zero] using hs))
  filter_upwards [isOpen_Ioo.mem_nhds h0,nearT] with δ hδ ht
  let t := (s : ℝ)+δ
  let ψ (y : V) := (maximalIntegralCurve Y ((s : ℝ),y) δ).2
  have diff : t-(s : ℝ) = δ := add_sub_cancel_left _ _
  have alive := (joint ((s : ℝ),x) hU δ hδ).1
  have localMetric (v w : TangentSpace (𝓡 φ.dim) x) := scale t (Ioo_subset_Icc_self ht) v w
    (diff.symm ▸ alive)
  apply physical_metric_scaling_of_suspended_flow_germ G (g s) (g t) Z sZ Y sY clock e se
    s δ x ?_ (fiber s hs x _ rfl).2 (fiber t ht (ψ x) _ rfl).2 ?_ v₀ w₀
  · filter_upwards [nearX] with y hy
    have ok := joint ((s : ℝ),y) hy δ hδ
    exact ⟨ok.1,ok.2.2⟩
  · intro v w
    have h := localMetric v w
    dsimp only at h
    rw [diff] at h
    exact h

end RicciFlow.VolumeDichotomy
