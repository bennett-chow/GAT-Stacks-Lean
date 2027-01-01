import Continuation.SpinCCompatibility.CoframeSmooth
import Continuation.SpinCCompatibility.Donor.LeviCivitaCartan4
import Continuation.SpinCCompatibility.TangentFormsDescent

/-! # The original metric connection matches the donor's literal Levi-Civita producer -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.Index
open DifferentialGeometry.Geometry.Connection

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The literal donor Koszul connection agrees with the original connection on smooth germs. -/
theorem originalLeviCivita_eq_donor (Y : ∀ y, TangentSpace I y) (x : M)
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    s.tangentMetricConnection Y x = LeviCivita s.metric Y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨s.metric.toRiemannianMetric⟩
  exact (LeviCivita_eq_current_on_differentiable s.metric Y x hY).symm

variable {s} (c : s.SmoothFrameLiftCover)

/-- Actual LC frame differentiation is local, including the coframe's off-domain extension. -/
theorem donorLeviCivita_coframe_single (a x : M) (hx : x ∈ c.cover a) (j : Fin 4) :
    LeviCivita s.metric
      (fun y => ((metricCoframe c a y).toContinuousLinearEquiv s.metric).symm
        (EuclideanSpace.single j 1)) x =
      s.tangentMetricConnection (c.frameColumn a j) x := by
  have hq := (contMDiffAt_metricCoframe_symm c a x hx
    (EuclideanSpace.single j 1)).mdifferentiableAt (by simp)
  have he := ((c.contMDiffOn_frameColumn a j).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [← originalLeviCivita_eq_donor s _ x hq]
  apply s.tangentMetricConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hq he Filter.univ_mem
  filter_upwards [(c.cover a).isOpen.mem_nhds hx] with y hy
  exact metricCoframe_symm_single c a y hy j

/-- The donor's precise Levi-Civita Cartan coefficient is the original actual tangent form. -/
theorem tangentForm_eq_leviCivitaCartanForm (a x : M) (hx : x ∈ c.cover a) :
    tangentForm c a x = Spin4.leviCivitaCartanForm s.metric (metricCoframe c a) x := by
  apply ContinuousLinearMap.ext
  intro v
  apply realEndMatrix_injective
  rw [tangentForm_apply, realEndMatrix_tangentMatrix]
  ext i j
  change c.frameConnectionMatrix a x v i j =
    Spin4.leviCivitaCartanForm s.metric (metricCoframe c a) x v
      (EuclideanSpace.single j 1) i
  rw [Spin4.leviCivitaCartanForm_apply _ _
    (fun u => (contMDiffAt_metricCoframe_symm c a x hx u).of_le (by simp)),
    donorLeviCivita_coframe_single c a x hx]
  change _ = metricCoframe c a x (s.tangentMetricConnection (c.frameColumn a j) x v) i
  rw [metricCoframe_coordinate c a x hx]
  rfl

/-- The constructed genuine SpinC connection satisfies the donor's literal LC condition. -/
theorem spinCConnectionForms_leviCivita (a x : M) (hx : x ∈ c.cover a) :
    (spinCConnectionForms c).tangentForm a x =
      Spin4.leviCivitaCartanForm s.metric (metricCoframe c a) x :=
  tangentForm_eq_leviCivitaCartanForm c a x hx

end Smoothability.SpinSpinCCompatibility
