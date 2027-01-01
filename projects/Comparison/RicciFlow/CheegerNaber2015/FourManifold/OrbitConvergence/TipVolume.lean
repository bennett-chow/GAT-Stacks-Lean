import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.AnnularDensity
import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.Lower

/-! Exact two-sided convergence of original volumes at a four-dimensional flat cone tip. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation "V" => EuclideanSpace ℝ (Fin 4)
universe u

/-- The original unit-ball volumes converge to the Euclidean four-ball volume divided
by the order of the free orthogonal action, from ordinary pointed convergence alone. -/
theorem tendsto_volume_at_flat_orbit_tip
    (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ]
    (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : V, A.val x = x → x = 0)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    (hRic : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, RicciBoundedBelow (g i) ((4 - 1 : ℕ) * (-d))) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    TendstoPointedGromovHausdorff M p (orbitProjection Γ 0) →
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) 1)) atTop
      (𝓝 (euclideanUnitBallVolume 4 / (Fintype.card Γ : ℝ))) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ V) := ⟨by simp⟩
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let μ (i : ℕ) := riemannianVolumeMeasure (𝓡 4) (M i) (g i)
  let : ∀ i, SigmaFinite (μ i) := fun i => riemannianVolumeMeasure_sigmaFinite (g i)
  let : ∀ i, IsFiniteMeasureOnCompacts (μ i) := fun i =>
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  let w := euclideanUnitBallVolume 4
  let N : ℝ := Fintype.card Γ
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hw : 0 < w := euclideanUnitBallVolume_pos _
  have hfin i : μ i (ball (p i) 1) ≠ ⊤ := measure_ball_lt_top.ne
  intro hlim
  simp only [riemannianBallOf_eq_toPseudoMetricSpace_ball]
  apply tendsto_order.mpr
  constructor
  · intro u hu
    apply eventually_lt_unit_volume_of_annular_lower Γ μ hlim hfin _ hu
    intro c hc hcω t ht
    obtain ⟨s₀,hs₀,H⟩ := exists_uniform_annular_lower_volume_radius.{u} Γ hfree ht hc hcω
    refine ⟨s₀,hs₀,fun s hs hr => ?_⟩
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using H s hs hr M g hg p hRic hlim
  · intro u hu
    by_contra hno
    obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hno)
    have hu₀ : 0 < u := (div_pos hw hN).trans hu
    have hv i : ENNReal.ofReal u ≤ μ (σ i) (ball (p (σ i)) 1) :=
      (ENNReal.ofReal_le_iff_le_toReal (hfin (σ i))).mpr (le_of_not_gt (hbad i))
    have hh := group_order_mul_noncollapse_le_euclidean_unitVolume (fun i => M (σ i))
      (fun i => g (σ i)) (fun i => hg (σ i)) (fun d hd => hσ.tendsto_atTop.eventually (hRic d hd))
      (by decide) Γ hfree (fun i => p (σ i)) hu₀.le
      (Eventually.of_forall fun i => by simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball]
                                        using hv i) (hlim.comp hσ.tendsto_atTop)
    have hle : u ≤ w / N := (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using hh)
    exact (not_lt_of_ge hle) hu

end DifferentialGeometry.FourManifold
