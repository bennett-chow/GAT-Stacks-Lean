import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.VolumeWindows
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.SelectedDiagonal
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.PinchedModel
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound

/-! Every prescribed proper tangent at the marked limit point is a finite Euclidean quotient. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- The finite list is fixed before the sequence, its marked limit, and all tangent
scales. A prescribed tangent space itself is identified by a marked global isometry. -/
theorem exists_finite_quotients_for_centered_tangents {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V 3),
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
      (_hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ 3),
      letI : ∀ i, MeasurableSpace (M i) := fun _ => borel _
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
        (riemannianBallOf (g i) (o i) 1)) →
      ∀ (X : Type*) [MetricSpace X] (x : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o x → ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] (b : Y),
      IsTangentCone x b → ∃ Q ∈ models, letI := deckFintype Q
        ∃ F : Y ≃ᵢ euclideanOrbitSpace Q.ρ.range, F b = orbitProjection Q.ρ.range 0 := by
  obtain ⟨models,H⟩ := exists_finite_quotients_for_pinched_blowups hv
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ x
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim Y _ _ b ht
  obtain ⟨r,hr,hr₀,hT⟩ := ht
  let P i := logVolumeRatio (g i) 1 (o i)
  have hR i := ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 (hRic i)
  have hm i : MonotoneOn (P i) (Ioi 0) := logVolumeRatio_monotoneOn _ (hg i) zero_le_one
    (by simpa using hR i) _
  have hb (i : ℕ) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) : P i s ∈
      Icc 0 (Real.log ((euclideanUnitBallVolume 4 * 3^4 * Real.exp (Real.sqrt 1*9)) / v)) := by
    refine ⟨logVolumeRatio_nonneg _ (hg i) zero_le_one (by simpa using hR i) _ hs,
      (hm i hs (show (0:ℝ) < 1 from zero_lt_one) hs₁).trans ?_⟩
    have hf := (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) zero_lt_one).2
    have hnc := ENNReal.toReal_mono hf (hvol i)
    rw [ENNReal.toReal_ofReal hv.le] at hnc
    exact logVolumeRatio_one_le _ (hg i) (by simp) zero_le_one le_rfl hv (by simpa using hR i)
      (o i) hnc (by norm_num [riemannianBallOf,riemannianEDistOf_self])
  obtain ⟨φ,hφ,α,hα,e,he,hp⟩ := exists_pinched_windows_at_prescribed_scales P hm hb hr hr₀
  let s i := r (α i)
  let L (i : ℕ) := (i:ℝ)+1
  have hT' : @TendstoPointedGromovHausdorff (fun _ => X)
      (fun i => (inferInstance : PseudoMetricSpace X).rescale (s i)⁻¹ (inv_pos.mpr (hr (α i))))
      (fun _ => x) Y _ b := fun R hR' ε hε => hα.tendsto_atTop.eventually (hT R hR' ε hε)
  have hscaled := (hlim.comp hφ.tendsto_atTop).exists_rescaled_subsequence_with
    (fun i => (s i)⁻¹) (fun i => inv_pos.mpr (hr (α i))) hT'
    (fun i k => P (φ k) (L i*s i) - P (φ k) (s i/L i) ≤ e i) (fun i => (hp i).2)
  obtain ⟨ψ,_,hpin,hdiag⟩ := hscaled
  let f := φ ∘ ψ
  apply H (fun i => M (f i)) (fun i => g (f i)) (fun i => hg _) (fun i => o _) (fun i => hRic _)
    s L e (fun i => hr _) (fun i => (hp i).1) (hr₀.comp hα.tendsto_atTop)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) he hpin (fun i => hvol _) Y b
  let m := fun i => (scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr (α i))))
    (g (f i))).toPseudoMetricSpace
  have h : m = (fun i => (g (f i)).toPseudoMetricSpace.rescale (s i)⁻¹
      (inv_pos.mpr (hr (α i)))) :=
    funext fun i => (g (f i)).toPseudoMetricSpace_tangent_scale (s i) (hr (α i))
  exact Eq.mpr (congrArg (fun t => @TendstoPointedGromovHausdorff (fun i => M (f i))
    t (fun i => o (f i)) Y _ b) h) hdiag

end DifferentialGeometry.FourManifold
