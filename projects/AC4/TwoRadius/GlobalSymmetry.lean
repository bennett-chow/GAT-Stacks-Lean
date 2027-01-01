import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! Global consequences of symmetry data used on the simply connected
filling. In the analytic argument the functions live on a connected
manifold; equality of germs is checked in ordinary coordinate charts. -/

open Filter Set Topology
open scoped Pointwise
noncomputable section
namespace TwoRadius.Symmetry

/-- For example, once a collar Killing field has analytically extended,
this lemma continues X(f)=0 if its scalar derivative is chartwise analytic.
It applies also to the scalar components of other analytically continued
identities, whenever those components are globally defined functions. -/
theorem analytic_identity_on_manifold {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]
    {u v : M → F}
    (hu : ∀ x : M, AnalyticOnNhd ℝ (u ∘ (chartAt E x).symm) (chartAt E x).target)
    (hv : ∀ x : M, AnalyticOnNhd ℝ (v ∘ (chartAt E x).symm) (chartAt E x).target)
    (seed : ∃ p : M, u =ᶠ[𝓝 p] v) : u=v := by
  let G := {x : M | u =ᶠ[𝓝 x] v}
  have op : IsOpen G := isOpen_setOfPred_eventually_nhds
  have closed : IsClosed G := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (by
    intro x hx
    let e := chartAt E x
    have ex : x∈e.source := mem_chart_source E x
    obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source ex)
    let B := Metric.ball (e x) r
    have center : e x∈B := Metric.mem_ball_self hr
    have near : ∀ᶠ z in 𝓝 x, z∈e.source ∧ e z∈B :=
      (show ∀ᶠ z in 𝓝 x, z∈e.source from e.open_source.mem_nhds ex).and ((e.continuousAt ex).eventually (Metric.isOpen_ball.mem_nhds center))
    filter_upwards [near] with z hz
    intro gz
    have localEq : u ∘ e.symm =ᶠ[𝓝 (e z)] v ∘ e.symm := by
      have th := (e.continuousAt_symm (e.map_source hz.1)).tendsto
      rw [e.left_inv hz.1] at th
      exact (show u =ᶠ[𝓝 z] v from gz).comp_tendsto th
    have eqB := ((hu x).mono ball).eqOn_of_preconnected_of_eventuallyEq ((hv x).mono ball)
      (convex_ball (e x) r).isPreconnected hz.2 localEq
    apply hx
    filter_upwards [near] with y hy
    have hy' : u (e.symm (e y))=v (e.symm (e y)) := eqB hy.2
    simpa only [e.left_inv hy.1] using hy'))
  have allG := (show IsClopen G from ⟨closed,op⟩).eq_univ seed
  exact funext fun x => (show u =ᶠ[𝓝 x] v from (show x∈G by rw [allG]; trivial)).eq_of_nhds

/-- In a continuous proper action, preservation of a continuous potential
with one nonempty compact level cuts out a compact group of symmetries. -/
theorem compact_potential_symmetries {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [ProperSMul G M]
    {f : M → ℝ} (hf : Continuous f) (p : M) (level : IsCompact (f ⁻¹' {f p})) :
    IsCompact {g : G | ∀ x : M, f (g • x)=f x} := by
  have closed : IsClosed {g : G | ∀ x : M, f (g • x)=f x} :=
    by
      simp only [ofPred_forall]
      exact isClosed_iInter (fun x => isClosed_eq (hf.comp (continuous_id.smul continuous_const)) continuous_const)
  apply (ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) (isCompact_singleton (x := p)) level).of_isClosed_subset closed
  intro g h
  exact ⟨g • p,smul_mem_smul_set (mem_singleton p),h p⟩

end TwoRadius.Symmetry
