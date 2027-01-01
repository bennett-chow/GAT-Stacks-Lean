import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.ModelLimit
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.PinchedLimits
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.TangentNoncollapse
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! Identify a prescribed convergent blowup on expanding pinched windows. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- A single finite list works for all prescribed proper pointed limits of normalized
shrinking blowups having vanishing variation on expanding volume windows. -/
theorem exists_finite_quotients_for_pinched_blowups {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V 3),
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
      (_hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ 3)
      (s L e : ℕ → ℝ) (hs : ∀ i, 0 < s i), (∀ i, s i ≤ 1) → Tendsto s atTop (𝓝 0) →
      Tendsto L atTop atTop → Tendsto e atTop (𝓝 0) →
      (∀ i, logVolumeRatio (g i) 1 (o i) (L i*s i) -
        logVolumeRatio (g i) 1 (o i) (s i/L i) ≤ e i) →
      letI : ∀ i, MeasurableSpace (M i) := fun _ => borel _
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
        (riemannianBallOf (g i) (o i) 1)) →
      ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] (b : Y),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i =>
        (scaleMetric ((s i)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o b → ∃ Q ∈ models, letI := deckFintype Q
      ∃ F : Y ≃ᵢ euclideanOrbitSpace Q.ρ.range, F b = orbitProjection Q.ρ.range 0 := by
  let w := v / ((2:ℝ)^4 * hyperbolicRadialVolume 1 3 2)
  have hw : 0 < w := div_pos hv (mul_pos (by norm_num)
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num)))
  obtain ⟨models,_,H⟩ := exists_catalogued_orbit_limit hw
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic s L e hs hs₁ hs₀ hL he hpin
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol Y _ _ b
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let G i := scaleMetric ((s i)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
  intro hlim
  have hcurv i : RicciBoundedBelow (g i) (-3) := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 (hRic i)
  obtain ⟨ψ,Z,mZ,cZ,hψ,hcone⟩ := exists_conical_blowup_of_pinched_volume_windows M g hg hcurv o
    hs hs₁ hs₀ hL he hpin
  have hmass i : ENNReal.ofReal w ≤
      riemannianVolumeMeasure (𝓡 4) (M i) (G i) (riemannianBallOf (G i) (o i) 1) := by
    simpa only [w,finrank_euclideanSpace_fin,Nat.reduceSub,zero_add] using
      tangent_scale_unit_ball_volume_lower (g i) (hg i) (o i) (o i) (q := 1) (D := 0)
        zero_le_one le_rfl hv (hs i) (hs₁ i) (by simpa using hcurv i)
        (by rw [riemannianEDistOf_self,ENNReal.toReal_zero]) (hvol i)
  have hR (i : ℕ) (x : M i) : Real.sqrt (normSq0S (G i) x 2 (metricRicciAt (G i) x)) ≤
      (s i)^2*3 := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv]
    exact mul_le_mul_of_nonneg_left (hRic i x) (sq_nonneg _)
  have hzero : Tendsto (fun i => (s i)^2*3) atTop (𝓝 0) := by simpa using (hs₀.pow 2).mul_const 3
  obtain ⟨Q,hQ,hQlim⟩ := H (fun i => M (ψ i)) (fun i => G (ψ i))
    (fun i => (hg _).scaleMetric _ _) (fun i => o (ψ i)) (hzero.comp hψ.tendsto_atTop)
    (.of_forall fun i => hR (ψ i)) (.of_forall fun i => hmass (ψ i)) hcone
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  exact ⟨Q,hQ,(hlim.comp hψ.tendsto_atTop).exists_isometryEquiv hQlim⟩

end DifferentialGeometry.FourManifold
