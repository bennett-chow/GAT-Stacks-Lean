import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Cover
import RicciFlow.CheegerNaber2015.CodimensionTwo.DiskEstimates.Distances
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

/-! Uniform Euclidean disks centered at each nonzero lift of an original inward chart. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}

/-- Each fixed nonzero Euclidean lift has an eventual common translated coordinate disk.
Both its true lower and upper tangent-length bounds are independent of the original source. -/
theorem exists_uniform_translated_inward_disk
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (hε : ε ≤ 1 / 2)
    {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) :
    ∃ R > (0:ℝ), ∀ᶠ i in atTop,
      ∃ D : PartialDiffeomorph (𝓡 4) (𝓡 4) V (M i) ∞,
        ball 0 R ⊆ D.source ∧
        (∀ z ∈ ball (0:V) R, D z = P i (roundShellCover Q (z+x))) ∧
        IsUniformlyEllipticOn (g i) D (ball 0 R) (1/2) 2 := by
  let t := Topology.translateDiffeomorph x
  have hloc := (t.isLocalDiffeomorph (0 : V)).comp J _ (show
    IsLocalDiffeomorphAt (𝓡 4) J ∞ (roundShellCover Q) (t 0) by
      change IsLocalDiffeomorphAt (𝓡 4) J ∞ (roundShellCover Q) (0+x)
      simpa using isLocalDiffeomorphAt_roundShellCover Q hx)
  obtain ⟨F,hF,he⟩ := hloc
  let U := F.source ∩ (fun z : V => ‖z+x‖) ⁻¹' Ioo (‖x‖/2) b
  have hnorm : Continuous (fun z : V => ‖z+x‖) := (continuous_id.add continuous_const).norm
  have hU : U ∈ 𝓝 (0:V) := inter_mem (F.open_source.mem_nhds hF)
    (hnorm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
      change ‖x‖/2 < ‖0+x‖ ∧ ‖0+x‖ < b
      simpa only [zero_add] using And.intro (half_lt_self (norm_pos_iff.mpr hx)) hb)))
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨R,hR,?_⟩
  filter_upwards [ha.eventually_lt_const (half_pos (norm_pos_iff.mpr hx))] with i hi
  let D := F.trans (P i)
  let f := P i ∘ roundShellCover Q
  have hn {z : V} (hz : z ∈ ball 0 R) : z+x ≠ 0 :=
    norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr hx)).trans (hRU hz).2.1)
  have hp {z : V} (hz : z ∈ ball 0 R) : roundShellCover Q (z+x) ∈ (P i).source := by
    apply (H i).source
    change a i < (roundShellCover Q (z+x)).1.val ∧ (roundShellCover Q (z+x)).1.val < b
    rw [roundShellCover_radius _ _ (hn hz)]
    exact ⟨hi.trans (hRU hz).2.1,(hRU hz).2.2⟩
  have he' {z : V} (hz : z ∈ ball 0 R) : roundShellCover Q (z+x) = F z := he (hRU hz).1
  have hag : EqOn (f ∘ fun z : V => z+x) D (ball 0 R) := fun _ hz =>
    congrArg (P i) (he' hz)
  have hsrcD {z : V} (hz : z ∈ ball 0 R) : z ∈ D.source := by
    refine ⟨(hRU hz).1,?_⟩
    change F z ∈ (P i).source
    rw [← he' hz]
    exact hp hz
  refine ⟨D,fun _ hz => hsrcD hz,fun z hz => (hag hz).symm,?_⟩
  apply ellipticOn_of_embedded_disk_error (δ := ε) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  intro z hz v w
  have hψ : MDifferentiableAt (𝓡 4) (𝓡 4) f (z+x) :=
    ((P i).mdifferentiableAt (by simp) (hp hz)).comp (z+x)
      ((isLocalDiffeomorphAt_roundShellCover Q (hn hz)).mdifferentiableAt (by simp))
  have hd : HasFDerivAt (fun w : V => w+x) (ContinuousLinearMap.id ℝ V) z :=
    (hasFDerivAt_id z).add_const x
  have hh := pullbackMetricCoefficients_fderiv_of_eqOn (g i) isOpen_ball hz
    hd.differentiableAt hψ hag v w
  rw [hd.fderiv] at hh
  rw [← hh]
  exact (H i).cartesian_bilinear (hn hz) (hp hz) v w

end DifferentialGeometry.FourManifold
