import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.RegularCore
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Original
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.MarkedChart

/-! One actual, radially marked and angularly consistent chart for every selected terminal neck. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- Uniform finite angular models of the long marked necks on the original selected edges.
The chart has the same angle from its innermost marked cut to the outermost one. -/
theorem exists_terminal_body_seed_charts {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3), ∃ η > (0 : ℝ),
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4 ^ 4 * v) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (δ : ℝ)
      (a : M) (A : TerminalBodySeed g hg δ a), 0 < δ → δ ≤ η →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      HasFourVolumeLowerBound g v → ∃ Q ∈ models, ∃ P,
        IsInwardQuotientChart g A.center Q (dyadicRadius A.last / 2)
          (2 * dyadicRadius A.index) ε P := by
  classical
  obtain ⟨models,ho,Hm⟩ := exists_measured_fixedWindow_catalogue
    (show 0 < Real.exp (-6)/4^4*v by positivity)
  obtain ⟨γ,hγ,Hg⟩ := exists_buffered_inward_quotient_chart_of_marked_shells models hε
  obtain ⟨t,ht,Hs⟩ := Hm.dyadic hγ
  refine ⟨models,t/4,by positivity,ho,?_⟩
  intro M _ _ _ _ _ _ _ g hg δ a A hδ hδt hRic hV
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have ha : A.index ≤ A.last := by
    by_contra! h
    linarith [A.depth A.last A.greatest,dyadicRadius_antitone h.le,dyadicRadius_pos A.index]
  obtain ⟨N,hN⟩ := Nat.exists_eq_add_of_le ha
  have hterminal := A.greatest.1
  change Real.log _ - δ ≤ logVolumeRatio g δ A.center (dyadicRadius A.last/4) at hterminal
  rw [hN] at hterminal
  have hcur := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have hupper := (abs_lt.mp A.label.order).2
  have hd := annularVolumeDrop_lt_on_terminal_interval hg hδ.le (by simpa [neg_mul] using hcur)
    A.label.good (show logVolumeRatio g δ A.center (dyadicRadius A.index) <
      Real.log (Nat.card A.model.Γ) + δ/2 by linarith) hterminal
  have hv₁ : ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g
      (riemannianBallOf g A.center 1) :=
    (ENNReal.ofReal_le_ofReal (by
      simpa [Measure.real] using (hV A.center 1 zero_lt_one le_rfl))).trans ENNReal.ofReal_toReal_le
  have hx : A.center ∈ riemannianBallOf g A.center 1 := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; norm_num
  have hex (j : Fin (N+1)) : ∃ Q ∈ models, HasMarkedDyadicShell g A.center (A.index+j) γ Q := by
    obtain ⟨Q,hQ,h⟩ := Hs M g hg A.center δ hδ.le (by linarith) hRic hv₁ A.center hx _
      ((hd j).trans_le (by linarith))
    exact ⟨Q,hQ,h.shell⟩
  choose Q hQ e he using hex
  obtain ⟨P,hP⟩ := Hg M g A.center A.index N Q e hQ he
  exact ⟨Q 0,hQ 0,P,by simpa only [hN,one_div,div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using hP⟩

end DifferentialGeometry.FourManifold
