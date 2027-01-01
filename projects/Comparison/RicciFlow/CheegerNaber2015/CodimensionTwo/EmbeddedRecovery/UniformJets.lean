import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.MovingCenters
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Gram

/-! Uniform native gradient and Hessian errors throughout the prescribed inner disk. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
  {Φ : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M i) ∞}
  {w : ∀ i, Fin n → M i → ℝ} {v : ℕ → Fin n → Euc n → ℝ} {W : TwoBallComparisons g p}

theorem eventually_uniform_jets_in_embedded_disk (H : IsDiskReplacementSequence g Φ id w v)
    (T : IsTrackedDisk g p Φ W) (hc : ∀ i, RiemannianMetricComplete (g i))
    (hl : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i)
    {b : ℝ} (hb : 0 < b) (hcharts : ∀ i, ∀ z ∈ closedBall 0 (11 / 10 : ℝ),
      HasEllipticChart (g i) (1 / 2) 2 (Φ i z) b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ closedBall 0 (11 / 10 : ℝ),
      ‖HorizontalLift.gram (g i) (w i) (Φ i z) - HorizontalLift.identity n‖ < ε ∧
      HorizontalLift.hessianSum (g i) (w i) (Φ i z) < ε ∧
      ∀ j, Real.sqrt (normGradSqFun (g i) (w i j) (Φ i z)) ≤ 2 := by
  classical
  by_contra hno
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hno)
  simp only [not_forall] at hbad
  choose z hz hf using hbad
  obtain ⟨τ,_,hG,hH⟩ := exists_subseq_flat_jets_in_embedded_disk (H.reindex σ hσ) (T.reindex σ hσ)
    (fun i => hc (σ i)) (fun i => hl (σ i)) (hη.comp hσ.tendsto_atTop) (fun i => hRic (σ i)) hb
    z hz (fun i => hcharts (σ i) (z i) (hz i))
  let idx i := σ (τ i)
  let x i := Φ (idx i) (z (τ i))
  have hMat : Tendsto (fun i => HorizontalLift.gram (g (idx i)) (w (idx i)) (x i))
      atTop (𝓝 (HorizontalLift.identity n)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [HorizontalLift.identity,Matrix.one_apply,HorizontalLift.gram,gradientGram,
      Matrix.of_apply,idx,x,id_eq] using hG j k
  have hg₀ : Tendsto (fun i => ‖HorizontalLift.gram (g (idx i)) (w (idx i)) (x i) -
      HorizontalLift.identity n‖) atTop (𝓝 0) := by
    simpa using (hMat.sub_const (HorizontalLift.identity n)).norm
  have hh₀ : Tendsto (fun i => HorizontalLift.hessianSum (g (idx i)) (w (idx i)) (x i))
      atTop (𝓝 0) := by
    have he := tendsto_finsetSum Finset.univ fun j _ =>
      Real.continuous_sqrt.continuousAt.tendsto.comp (hH j)
    simpa only [Function.comp_def, Real.sqrt_zero, Finset.sum_const_zero,
      HorizontalLift.hessianSum,x,idx,id_eq] using he
  have hd : ∀ᶠ i in atTop, ∀ j, Real.sqrt (normGradSqFun (g (idx i)) (w (idx i) j) (x i)) ≤ 2 := by
    apply eventually_all.mpr
    intro j
    have he : Tendsto (fun i => normGradSqFun (g (idx i)) (w (idx i) j) (x i)) atTop (𝓝 1) := by
      simpa only [normGradSqFun_def,ite_true,x,idx,id_eq] using hG j j
    filter_upwards [he.eventually_lt_const (by norm_num : (1:ℝ) < 4)] with i hi
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by nlinarith⟩
  obtain ⟨i,hi,hi',hi''⟩ :=
    ((hg₀.eventually_lt_const hε).and ((hh₀.eventually_lt_const hε).and hd)).exists
  exact hf (τ i) ⟨hi,hi',hi''⟩

end DifferentialGeometry.HarmonicRadius
