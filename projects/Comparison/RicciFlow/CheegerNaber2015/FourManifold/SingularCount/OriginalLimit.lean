import RicciFlow.CheegerNaber2015.FourManifold.SingularCount.SourcePacking
import RicciFlow.CheegerNaber2015.FourManifold.SingularCount.MarkedPoints

/-! # Local singular-point count in Corollary 8.84 for original four-dimensional limits -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- The singular locus of the actual pointed limit contains a uniformly bounded number of
points in its unit ball. Singular points are defined by failure of a proper Euclidean tangent.
The bound depends only on the original unit-ball noncollapse. -/
theorem exists_local_singular_point_bound {v : ℝ} (hv : 0 < v) :
    ∃ N : ℕ, ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i),
      (∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3) →
      ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (o : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
        (riemannianBallOf (g i) (p i) 1)) →
      TendstoPointedGromovHausdorff M p o → (singularLocus 4 X ∩ ball o 1).encard ≤ N := by
  classical
  obtain ⟨N, H⟩ := exists_packing_bound_for_small_harmonic_radius.{u} hv
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic X _ _ o
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  obtain ⟨σ, _, ⟨C⟩⟩ := hlim.exists_expandingPointedComparisons
  have hVr (i : ℕ) : v ≤ (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) 1) := by
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 4) (M i) (g i)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
    have hv' := hvol i
    rw [riemannianBallOf_eq_toPseudoMetricSpace_ball] at hv' ⊢
    simpa only [ENNReal.toReal_ofReal hv.le, Measure.real] using
      ENNReal.toReal_mono measure_ball_ne_top hv'
  have hcount (J : Type u) [Fintype J] (z : J → X) (hz : Function.Injective z)
      (hSing : ∀ j, z j ∈ singularLocus 4 X ∩ ball o 1) : Fintype.card J ≤ N := by
    obtain ⟨q, hq, hp, hd⟩ := C.exists_lifts_with_convergent_distances z
    obtain ⟨r, hr, hr1, hsep⟩ := exists_separation_radius_of_finite_injection z hz
    have hρ (j : J) : ∀ᶠ i in atTop,
        ellipticHarmonicRadius (g (σ i)) (1/2) 2 (q j i) ≤ ENNReal.ofReal r := by
      obtain ⟨Y, dY, hY, y, ht, hbad⟩ := mem_singularLocus_iff.mp (hSing j).1
      have h := tendsto_ellipticHarmonicRadius_zero_of_nonEuclidean_tangent
        (fun i => M (σ i)) (fun i => g (σ i)) (q j) (z j) y ht hbad (hq j)
      exact (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hr)).mono fun _ hi => hi.le
    have hmem (j : J) : ∀ᶠ i in atTop, q j i ∈ ball (p (σ i)) 1 :=
      (hp j).eventually_lt_const (mem_ball.mp (hSing j).2)
    have hdist (j k : J) : ∀ᶠ i in atTop, j ≠ k → 2*r ≤ dist (q j i) (q k i) := by
      by_cases hjk : j = k
      · exact Eventually.of_forall fun _ hh => False.elim (hh hjk)
      · exact ((hd j k).eventually (Ioi_mem_nhds (hsep j k hjk))).mono fun _ hi _ => le_of_lt hi
    obtain ⟨i, hm, hR, hD⟩ := ((eventually_all.mpr hmem).and ((eventually_all.mpr hρ).and
      (eventually_all.mpr fun j => eventually_all.mpr (hdist j)))).exists
    exact H _ (g (σ i)) (hg (σ i)) (p (σ i)) (hRic (σ i)) (hVr (σ i)) J
      (fun j => q j i) r hr hr1 hm hR hD
  by_contra! hbad
  have hbig : ((N + 1 : ℕ) : ℕ∞) ≤ (singularLocus 4 X ∩ ball o 1).encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr hbad
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq hbig
  have hfin := Set.finite_of_encard_eq_coe hcard
  let := hfin.fintype
  have HN := hcount T Subtype.val Subtype.val_injective (fun j => hT j.property)
  have heq : (Fintype.card T : ℕ∞) = N + 1 := by
    simpa only [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_add, Nat.cast_one]
      using hcard
  have HN' : (Fintype.card T : ℕ∞) ≤ N := by exact_mod_cast HN
  rw [heq] at HN'
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)).not_ge (by simpa using HN')

end DifferentialGeometry.FourManifold
