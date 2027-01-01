import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureDerivativeBounds
/-
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar

/-!
# Crossing every recent cutoff or finding the cap where a trace starts

The history may contain many surgeries in the test interval. The stage index
at its bottom is chosen from the actual finite record. A single material
spacetime patch represents the original terminal open set in the survivor case.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
variable (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)

/-- A time fraction shared by every terminal height of one trajectory estimate. -/
def theta (C : ℝ≥0) : ℝ := 1 / (8 * (1 + C))

/-- Choose the bottom stage so that a cutoff exactly at the bottom is
represented by its forward metric. Only strict later events must be crossed. -/
theorem stage_at_bottom {c : ℝ} (hc : 0 ≤ c) :
    ∃ first : Fin (H.eventCount + 1), first ≤ last ∧ H.time first ≤ c ∧
      ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ := by
  by_cases hlast : H.time last ≤ c
  · refine ⟨last, le_rfl, hlast, ?_⟩
    intro j before after
    exact False.elim ((not_lt_of_ge after) (before.trans_lt j.castSucc_lt_succ))
  · have late := lt_of_not_ge hlast
    let t : Icc (0 : ℝ) H.horizon := ⟨c, hc, late.le.trans (H.time_le_horizon_at last)⟩
    refine ⟨H.activeStage t,
      H.time_strictMono.le_iff_le.mp ((H.activeStage_time_le t).trans late.le),
      H.activeStage_time_le t, ?_⟩
    intro j before _
    by_contra! earlier
    exact (not_lt_of_ge (H.le_activeStage t j.succ earlier)) (before.trans_lt j.castSucc_lt_succ)

/-- The time and reciprocal-curvature budgets at terminal scalar scale 3P. -/
theorem window_budget (C : ℝ≥0) {P : ℝ} (hP : 0 < P) :
    0 < theta C ∧ theta C ≤ 1 / 4 ∧ 6 * C * theta C ≤ 1 ∧
      6 * C * (T - (T - theta C / (3 * P))) * (3 * P) ≤ 1 := by
  have den : 0 < 8 * (1 + (C : ℝ)) := by positivity
  have pos : 0 < theta C := one_div_pos.mpr den
  have small : theta C ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [C.coe_nonneg])
  have used : 6 * C * theta C ≤ 1 := by
    rw [theta, ← mul_div_assoc, mul_one, div_le_iff₀ den, one_mul]
    linarith [C.coe_nonneg]
  refine ⟨pos, small, used, ?_⟩
  have eq : 6 * C * (T - (T - theta C / (3 * P))) * (3 * P) = 6 * C * theta C := by
    field_simp [hP.ne']
    ring
  rwa [eq]

/-- The same open footprint has a Ricci flow on the entire closed test window.
The restriction identities identify its metric with each actual surgical stage. -/
def MaterialPatch (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (phi : ℝ → ℝ) : Prop :=
  let f := H.backwardSurvivorIncomingFootprintMap first last rise G K
  (∀ x ∈ K, Nonempty (BackwardPointTrace H first last rise x.val)) ∧
  range f = K ∧ Function.Injective f ∧ ∃ (flow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last rise G K)) (hc : c ≤ T),
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        flow v = ((H.backwardSurvivorSlabMetric first last rise j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last rise G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    (∀ v ∈ Icc (H.time last) T,
      flow v = (H.backwardSurvivorIncomingMetric first last rise G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    flow T = localPullMetric L.metric f
      (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last rise G K) ∧
    IsSolutionOn ({ base := { metric := flow } } : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last rise G K)
      (RealTimeInterval.closed c T hc)) ∧
    ∀ v ∈ Icc c T, ∀ y, normSq0S (flow v) y 4 (metricRm04At (flow v) y) ≤
      (4 * Real.sqrt 3 * (3 * P + phi (12 * P) + phi 0)) ^ 2

/-- A failed trace has its actual terminal point, cutoff event, partial
backward trace and born cap point. The upper bounds refer to that cap. -/
def RecentCap (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (C : ℝ≥0) (p : CutoffParameters)
    (records : ∀ j : Fin H.eventCount, c < H.time j.succ →
      GeometricCutoffRecord H j p) : Prop :=
  ∃ x ∈ K, ¬ Nonempty (BackwardPointTrace H first last rise x.val) ∧
    ∃ (j : Fin H.eventCount), ∃ hc : c < H.time j.succ, first ≤ j.castSucc ∧
      ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl x.val,
      ∃ b : (H.event j).RetainedBoundaryIndex, ∃ v : ThreeBall,
        let S := (records j hc).static b
        let born := path.point j.succ le_rfl hl
        (H.event j).transition.trace.presentation
          ((H.event j).transition.trace.capping.cap b.val v) =
          Sum.inl born ∧ born = S.inclusion (S.witness.cap v) ∧
        metricScalarAt (H.event j).outputMetric born < 6 * P ∧ S.neck.scale < 12 * P ∧
        0 < S.neck.scale * (T - H.time j.succ) ∧
        S.neck.scale * (T - H.time j.succ) < 4 * theta C

/-- Fix the bottom and retain which recent records are used on the exceptional branch. -/
def WindowAlternative (K : Set G.terminalRegularOpen) (P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ)
    (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p) : Prop :=
  let c := T - theta C / (3 * P)
  ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last, H.time first ≤ c ∧
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ) ∧
    (MaterialPatch H last G L first rise K c P phi ∨
      RecentCap H last G first rise K c P C p records)

/-- For a family of sufficiently accurate canonical cap records, the alternative
is geometric. At a first failed crossing the scalar bound follows the trace,
and converts the positive scalar of the newly inserted cap to a bound on its
surgical scale. In the other case all the traces supply one material flow. -/
theorem material_flow_or_cap (D : ℝ) (hD : StandardCap.transitionEnd < D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (K : Set G.terminalRegularOpen), IsOpen K →
      ∀ (q P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ), 0 < q → q ≤ 3 * P → 0 < P →
      0 ≤ T - theta C / (3 * P) →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ x ∈ K, metricScalarAt L.metric x ≤ 4 * P) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event j).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y ∈ K, ∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v y.val →
        |derivWithin (fun t => G.flow.scalar t y.val) (Iic v) v| ≤
          C * G.flow.scalar v y.val ^ 2) →
      AdmissiblePinchingFunction phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      ∀ (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
        T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p),
      D ≤ p.modelRadius → p.modelAccuracy ≤ ε → 2 ≤ p.modelOrder →
      (∀ j hj b, ((records j hj).static b).hasCanonicalWindow) →
      WindowAlternative H last G L K P C phi p records := by
  obtain ⟨ε,hε,capPositive⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} D hD
  refine ⟨ε,hε,?_⟩
  intro H last T G L K hK q P C phi hq hqP hP room initial scalar deriv final adm pin endpin
    p records large accurate order canonical
  let c := T - theta C / (3 * P)
  obtain ⟨first,rise,early,cross⟩ := stage_at_bottom H last room
  obtain ⟨θpos,θquarter,budget,timeBudget⟩ := window_budget (T := T) C hP
  have hcs : c ≤ T := sub_le_self _ (div_nonneg θpos.le (by positivity))
  obtain outcome := H.backward_traces_on_set_or_recent_presented_cap first last rise G L initial K
    hq hqP θquarter budget cross (fun x hx => (scalar x hx).trans (by linarith))
    (fun j _ hl => deriv j hl) final
    (fun j hf hl => (records j (cross j hf hl)).old_eq_retained)
    (fun j hf hl => (records j (cross j hf hl)).static)
    (fun j hf hl b v => capPositive _ large accurate order _ (canonical j (cross j hf hl) b) v)
  refine ⟨first,rise,early,cross,?_⟩
  rcases outcome with allTraces | ⟨x,hx,j,hf,hl,path,b,v,failed,pres,born,low,scale,age,young,_⟩
  · left
    obtain ⟨cover,flow,slabs,terminal,metric,sol,bounds⟩ :=
      H.exists_backwardSurvivorIncomingFootprint_curvature_bound first last rise G L initial K
        hq hqP adm (fun j _ hl => deriv j hl) final (fun j _ hl => pin j hl) endpin
        (fun x hx => (scalar x hx).trans (by linarith)) allTraces early hcs timeBudget
    exact ⟨allTraces, cover.trans hK.interior_eq,
      H.backwardSurvivorIncomingFootprintMap_injective first last rise G K, flow, hcs, slabs,
      terminal, metric, sol, by
      simpa only [show 4 * (3 * P) = 12 * P by ring] using bounds⟩
  · right
    exact ⟨x,hx,failed,j,cross j hf hl,hf,hl,path,b,v,pres,born,by linarith,
      by linarith,age,young⟩

/-- A lower bound on all the recorded cutoff heights rules out a cap with
height strictly below 12P. Thus a full smooth material flow exists. -/
theorem material_of_cutoff_scales {K : Set G.terminalRegularOpen} {P : ℝ} {C : ℝ≥0}
    {phi : ℝ → ℝ} {p : CutoffParameters}
    {records : ∀ j : Fin H.eventCount, T - theta C / (3 * P) < H.time j.succ →
      GeometricCutoffRecord H j p}
    (outcome : WindowAlternative H last G L K P C phi p records)
    (fine : ∀ j hj b, 12 * P ≤ ((records j hj).static b).neck.scale) :
    ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last,
      H.time first ≤ T - theta C / (3 * P) ∧
      MaterialPatch H last G L first rise K (T - theta C / (3 * P)) P phi := by
  obtain ⟨first,rise,early,_,branch⟩ := outcome
  refine ⟨first,rise,early,?_⟩
  rcases branch with patch | cap
  · exact patch
  · obtain ⟨x,hx,failed,j,hj,hfirst,hl,path,b,v,_,_,_,scale,_⟩ := cap
    exact False.elim ((not_lt_of_ge (fine j hj b)) scale)

end RicciFlow.Book.NeckTrace

/-!
# A cap birth has a curvature scale comparable to the terminal height

The upper cap-model bound and the reciprocal scalar estimate on an actual
partial trace give the direction missing from the backward alternative.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Book.NeckTrace

universe u

/-- Quantify the lower scalar at the beginning of a short trace. -/
theorem birth_scalar_lower {P q terminal birth err : ℝ} (hP : 0 < P) (hq : 0 < q)
    (threshold : q ≤ P / 3) (height : 4 * P / 9 ≤ terminal)
    (recip : |(max q birth)⁻¹ - (max q terminal)⁻¹| ≤ err)
    (time : err ≤ 1 / (18 * P)) : 2 * P / 5 < birth := by
  have base : 0 < 4 * P / 9 := by positivity
  have hi := inv_anti₀ base (height.trans (le_max_right q terminal))
  have inv : (max q birth)⁻¹ < (2 * P / 5)⁻¹ := by
    calc (max q birth)⁻¹ ≤ (4 * P / 9)⁻¹ + 1 / (18 * P) := by linarith [(abs_le.mp recip).2]
      _ < (2 * P / 5)⁻¹ := by field_simp; linarith
  have bpos : 0 < 2 * P / 5 := by positivity
  have grows := (inv_lt_inv₀ (hq.trans_le (le_max_left q birth)) bpos).mp inv
  rcases lt_max_iff.mp grows with lo | yes
  · linarith
  · exact yes

/-- A single dimensional cap constant works for all births in sufficiently
accurate canonical charts. The time estimate is measured from this very
birth to the marked terminal slice, across every event met by the trace. -/
theorem comparable_cap_at_birth :
    ∃ B : ℝ, 0 < B ∧ ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount)
      (last : Fin (H.eventCount + 1)) (hl : j.succ ≤ last) {T : ℝ}
      (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric),
    G.flow.base.metric (H.time last) = H.initialMetric last →
    ∀ (x : G.terminalRegularOpen) (path : BackwardPointTrace H j.succ last hl x.val)
      (q P θ : ℝ) (C : ℝ≥0), 0 < q → q ≤ P / 3 → 0 < P →
    4 * P / 9 ≤ metricScalarAt L.metric x →
    6 * C * θ ≤ 1 → T - θ / (3 * P) ≤ H.time j.succ →
    (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
      ∀ y : (H.stage k.castSucc).Carrier, ∀ v ∈ Ioo (H.time k.castSucc) (H.time k.succ),
        q < (H.event k).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event k).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event k).incoming.flow.scalar v y ^ 2) →
    (∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v x.val →
      |derivWithin (fun t => G.flow.scalar t x.val) (Iic v) v| ≤ C * G.flow.scalar v x.val ^ 2) →
    ∀ {fixed : StaticCapScaffold} {D accuracy : ℝ} {m : ℕ} {b : (H.event j).RetainedBoundaryIndex}
      (chart : (H.event j).PresentedStaticCap fixed D m accuracy b), chart.hasCanonicalWindow →
      StandardCap.transitionEnd < D → accuracy ≤ 1 / 2 → 2 ≤ m → ∀ v : ThreeBall,
      path.point j.succ le_rfl hl = chart.inclusion (chart.witness.cap v) →
      let birth := metricScalarAt (H.event j).outputMetric (path.point j.succ le_rfl hl)
      2 * P / 5 < birth ∧ birth ≤ B * chart.neck.scale := by
  obtain ⟨B,hB,model⟩ := exists_uniform_presented_cap_scalar_abs_bound_of_canonical_window.{u}
  refine ⟨B,hB,?_⟩
  intro H j last hl T G L initial x path q P θ C hq small hP height budget time
    bound final fixed D accuracy m b chart canonical large precise order v born birth
  have recip := path.inv_max_scalar_initial_sub_incoming_terminal_le G L initial x hq
    (fun k hf hk t ht high => bound k hf hk _ t ht high) final
  rw [← H.event_output j] at recip
  have spent : (C : ℝ) * (T - H.time j.succ) ≤ 1 / (18 * P) := by
    have low := mul_le_mul_of_nonneg_left (show T - H.time j.succ ≤ θ / (3 * P) by linarith) C.2
    calc (C : ℝ) * (T - H.time j.succ) ≤ C * (θ / (3 * P)) := low
      _ ≤ 1 / (18 * P) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right budget hP.le]
  refine ⟨birth_scalar_lower hP hq small height recip spent,?_⟩
  have cap := model (H.event j) large precise order chart canonical v
  dsimp only [birth]
  rw [born, ← chart.scalar_eq (H.event j)]
  exact (le_abs_self _).trans cap

end RicciFlow.Book.NeckTrace

/-!
# Terminal curvature derivatives from a refined chart of a cap birth

The ambient cutoff records describe all events, including early ones.
Only the birth chart needs the late accuracy and order used to start
the standard-cap estimates.
-/

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Book.NeckTrace
universe u
private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

/-- Estimate a terminal closed ball reached from an inserted point. The chart
may be a high-order refinement of the data in the ambient cutoff record.
Its scale and the scalar threshold are compared in the hypotheses. -/
theorem terminal_jets_of_independent_birth_chart
    (N : ℕ) (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ B : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (ambient : CutoffParameters)
        (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k ambient)
        (parameters : CutoffParameters) (b : (H.event j).RetainedBoundaryIndex)
        (S : (H.event j).PresentedStaticCap parameters.fixed parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy b),
      S.hasCanonicalWindow → D + 1 ≤ parameters.modelRadius →
      max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * S.neck.scale →
      1 ≤ a₀ * S.neck.scale →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c,
        (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      S.neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : ThreeBall) (x : G.terminalRegularOpen)
        (A : BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = S.inclusion (S.witness.cap z) →
      ∀ (Q Cscale d ρ : ℝ) (hQ : 0 < Q), 0 < Cscale →
      S.neck.scale ≤ Cscale * Q → 0 ≤ d → 0 ≤ ρ →
      ∀ y : G.terminalRegularOpen,
      riemannianEDistOf L.metric x y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
      2 * StandardCap.transitionEnd + (d + ρ) * Real.sqrt Cscale < r / 2 →
      ∀ p ∈ riemannianClosedBallOf L.metric y (ρ / Real.sqrt Q), ∀ k ≤ N,
        curvDerivNormSq k (scaleMetric Q hQ L.metric) p ≤ Cscale ^ (k+2) * B ∧
        curvDerivNorm k (scaleMetric Q hQ L.metric) p ≤ Real.sqrt (Cscale ^ (k+2) * B) := by
  obtain ⟨C₀, hC₀, _, η, ε₀, δ₀, B, hB, hη, hε₀, hεhalf, hδ₀, hprepared⟩ :=
    exists_uniform_prepared_incoming_cap_closedBall_curvature_derivative_bound.{u, 0, 0, u}
      N D r eps C heps hepssmall hr hfit
  refine ⟨C₀, η, ε₀, δ₀, B, hC₀, hB, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H j last hle s G L hinit ambient records parameters b S hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth Q Cscale d ρ hQ hCscale
    hscale hd hρ y hnear hreserve
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  have hD : 0 < D := by
    have := StandardCap.transitionEnd_pos
    have := inv_pos.mpr heps
    linarith
  let inc : standardCapWindow D → standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      linarith)
  let uSmall : standardCapWindow D := ⟨u.val, by
    change ‖u.val‖ < D + 1
    have := inv_pos.mpr heps
    linarith⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv ThreeModel ThreeModel S.window v a)
        (mfderiv ThreeModel ThreeModel S.window v b) := by
    intro v a b
    rw [← H.event_output j]
    exact hmetric v a b
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall := by
    rw [Function.comp_apply, hinc, hucap]
    exact hbirth
  obtain ⟨Ξ, hΞ, hΞbirth, hΞpoint, hΞmetric, hΞjets, hball⟩ :=
    hprepared w hmargin hm hε H j.succ last hle s G L hinit S.window S.window_smooth
      S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap hmetric' ambient records
      hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  apply hball Q Cscale d ρ hQ hCscale hscale hd hρ y hnear
  change 2 * ‖u.val‖ + (d + ρ) * Real.sqrt Cscale < r / 2
  linarith


end RicciFlow.Book.NeckTrace

/-!
# Uniform terminal curvature derivatives on either backward history

Regularity comes from tracing a larger ball or from a high-order chart of the
particular cap where the trace fails. The chart is prepared at its birth and
the actual flow carries its estimates to the terminal time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u

/-- On a compact outer terminal ball the scalar is between 4P/9 and 4P.
For each requested order, sufficiently accurate late cap charts and ordinary
cutoff records give a bound on each derivative throughout the inner ball.
The uniform constants precede the history, its mark, its time, and P. -/
theorem terminal_derivatives_across_cutoffs (N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (C : ℝ≥0) (phi : ℝ → ℝ) (adm : AdmissiblePinchingFunction phi)
    (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ (D acc δ₀ μ Pmin : ℝ) (order : ℕ) (bound : ℕ → ℝ),
      0 < acc ∧ 0 < δ₀ ∧ 0 < μ ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (x : G.terminalRegularOpen) (q P : ℝ) (hP : 1 ≤ P),
      1 ≤ T → 0 < q → q ≤ μ * P → Pmin ≤ P →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event j).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v y →
        |derivWithin (fun t => G.flow.scalar t y) (Iic v) v| ≤ C * G.flow.scalar v y ^ 2) →
      (∀ y ∈ riemannianClosedBallOf L.metric x ((a + a) / Real.sqrt (3 * P)),
        4 * P / 9 ≤ metricScalarAt L.metric y ∧ metricScalarAt L.metric y ≤ 4 * P) →
      IsCompact (riemannianClosedBallOf L.metric x ((a + a) / Real.sqrt (3 * P))) →
      ∀ (ambient : CutoffParameters)
        (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j ambient),
      (∀ j : Fin H.eventCount, T - 1 < H.time j.succ → j.succ ≤ last →
        ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (p : CutoffParameters) (recent : ∀ j : Fin H.eventCount, T - 1 < H.time j.succ →
        GeometricCutoffRecord H j p), D ≤ p.modelRadius → p.modelAccuracy ≤ acc →
      order ≤ p.modelOrder → (∀ j hj b, ((recent j hj).static b).hasCanonicalWindow) →
      ∀ y ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt (3 * P)), ∀ m ≤ N,
        curvDerivNorm m (scaleMetric (3 * P) (by linarith) L.metric) y ≤ bound m := by
  let eps : ℝ := 1 / 1000
  let rcap := 10 * (StandardCap.transitionEnd + 1002)
  let D := 100 * (rcap + 1000)
  have rlarge : StandardCap.transitionEnd + eps⁻¹ + 1 < rcap := by
    dsimp [eps, rcap]; norm_num; linarith [StandardCap.transitionEnd_pos]
  have fits : 64 * (rcap + eps⁻¹) < D := by
    dsimp [D, rcap, eps]; norm_num; linarith [StandardCap.transitionEnd_pos]
  obtain ⟨C₀,η,accuracy,δ₀,Bcap,hC₀,_,hη,hacc,accHalf,hδ,jets⟩ :=
    terminal_jets_of_independent_birth_chart.{u} N D rcap eps C (by norm_num [eps])
      le_rfl rlarge fits
  have modelLarge : StandardCap.transitionEnd < D := by
    dsimp [D, rcap]; linarith [StandardCap.transitionEnd_pos]
  obtain ⟨ε,heps,positive⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} D modelLarge
  obtain ⟨B,hB,birth⟩ := comparable_cap_at_birth.{u}
  let μ := min (1/3 : ℝ) (2*C₀/(5*B))
  let θ := min (theta C) (η/4)
  let K := 4 * Real.sqrt 3 * (1 + phi 4 + phi 0)
  let shi := fun m => shiLocalUniformBound 3 m (K * (θ / 4))
    (((a / 2) / (4 * Real.exp (9 * K * θ))) * Real.sqrt K /
      (4 * Real.exp (9 * K * (θ / 4)))) * K / Real.sqrt (θ / 4) ^ m
  refine ⟨D+1,min accuracy ε,δ₀,μ,5*B/(2*a₀),max ⌈eps⁻¹⌉₊ N + 2,
    fun m => max (shi m) (Real.sqrt ((4:ℝ)^(m+2)*Bcap)),lt_min hacc heps,hδ,
    lt_min (by norm_num) (by positivity),?_⟩
  intro H last T G L x q P hP Tlate hq small large initial fixed lower pin pinLast
    deriv final heights compact ambient records ok p recent domain accuracy' order canonical
  have pos : 0 < P := zero_lt_one.trans_le hP
  have threshold : q ≤ P / 3 := by
    have mm : μ ≤ 1/3 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right mm pos.le]
  have μsmall : q ≤ (2*C₀/(5*B))*P :=
    small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le)
  have ⟨θpos,quarter,budget,_⟩ := window_budget (T := T) C pos
  have θlo : 0 < θ := lt_min θpos (by positivity)
  have θhi : θ ≤ theta C := min_le_left _ _
  have safe : 6 * (C:ℝ) * θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left θhi (by positivity)).trans budget
  have duration : θ / (3*P) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨first,rise,early,cross⟩ := stage_at_bottom H last
    (show 0 ≤ T - θ / (3*P) by linarith)
  have recentEvent (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) :
      T - 1 < H.time j.succ := by linarith [cross j hf hl]
  let R := riemannianClosedBallOf L.metric x ((a+a)/Real.sqrt (3*P))
  have room : D ≤ p.modelRadius := by linarith
  have enough : 2 ≤ p.modelOrder := by omega
  have epsOK : p.modelAccuracy ≤ ε := accuracy'.trans (min_le_right _ _)
  have acOK := accuracy'.trans (min_le_left accuracy ε)
  obtain fork := H.backward_traces_on_set_or_recent_presented_cap first last rise G L initial R
    hq (show q ≤ 3*P by linarith) (θhi.trans quarter) safe cross
    (fun y hy => ((heights y hy).2).trans (by linarith))
    (fun j _ hl => deriv j hl) (fun y _ => final y)
    (fun j hf hl => (recent j (recentEvent j hf hl)).old_eq_retained)
    (fun j hf hl => (recent j (recentEvent j hf hl)).static)
    (fun j hf hl b v => positive _ room epsOK enough _
      (canonical j (recentEvent j hf hl) b) v)
  rcases fork with traces | ⟨y,hy,j,hf,hl,path,b,v,_,_,born,_,capScale,_,young,_⟩
  · have out := H.curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace
      first last rise G L initial x ha.le ha hq (show q ≤ 3*P by linarith)
      (show 1 ≤ 3*P by linarith) θlo compact adm (fun k _ hk => deriv k hk)
      (fun y _ => final y) (fun k _ hk => pin k hk) pinLast
      (fun y hy => (heights y hy).2.trans (by linarith)) traces early safe
    exact fun y hy m _ => (out y hy m).trans (le_max_left _ _)
  · let S := (recent j (recentEvent j hf hl)).static b
    have chart := canonical j (recentEvent j hf hl) b
    obtain ⟨bhigh,bound⟩ := birth H j last hl G L initial y path q P θ C hq threshold pos
      (heights y hy).1 safe (cross j hf hl).le (fun k _ hk => deriv k hk) (final y.val)
      S chart (modelLarge.trans_le room) (acOK.trans accHalf) enough v born
    have scale : 2*P/5 ≤ B * S.neck.scale := bhigh.le.trans bound
    have qcap : q ≤ C₀ * S.neck.scale := by
      have rearr : (2*C₀/(5*B))*P = (2*P/5)*C₀/B := by ring
      rw [rearr] at μsmall
      apply μsmall.trans
      rw [div_le_iff₀ hB]
      nlinarith only [mul_le_mul_of_nonneg_right scale hC₀.le]
    have acap : 1 ≤ a₀ * S.neck.scale := by
      have size := (div_le_iff₀ (by positivity : 0 < 2*a₀)).mp large
      have prod := mul_le_mul_of_nonneg_right scale ha₀.le
      nlinarith only [size,prod,hB]
    have since (k : Fin H.eventCount) (hk : j.succ ≤ k.castSucc) : first ≤ k.castSucc :=
      hf.trans (j.castSucc_lt_succ.le.trans hk)
    have near : riemannianEDistOf L.metric y x ≤ ENNReal.ofReal ((a+a)/Real.sqrt (3*P)) := by
      rw [riemannianEDistOf_comm]
      exact hy
    have age : S.neck.scale * (T - H.time j.succ) ≤ η := by
      have mini : θ ≤ η / 4 := min_le_right _ _
      linarith only [show S.neck.scale * (T - H.time j.succ) < 4*θ from young,mini]
    have cap := jets H j last hl T G L initial ambient records p b S chart domain order
      acOK q a₀ hq qcap acap fixed lower (fun k hk kl => ok k (recentEvent k (since k hk) kl) kl)
      (fun k _ kl => deriv k kl) final age v y path born (3*P) 4 (a+a) a
      (by positivity) (by norm_num) capScale.le (by positivity) ha.le x near
      (by norm_num [rcap]; linarith [StandardCap.transitionEnd_pos])
    exact fun z hz m hm => (cap z hz m hm).2.trans (le_max_right _ _)

end RicciFlow.Book.NeckTrace
