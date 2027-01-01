/-
No license is granted by this file.
-/
import Mathlib.Topology.Algebra.Order.Field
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
# The backward time and the curvature bound in moving-mark units

A fixed time fraction in scalar units stays positive in the distance units
of the second blow-up. Sublinearity of the Hamilton–Ivey function makes the
actual material curvature bound uniform in these same units.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Topology NNReal

namespace RicciFlow.Book.NeckTrace

/-- Both dimensionless quantities have a limit on the same rows. On a
material patch, its curvature upper bound is the second expression times
4√3. Its backward duration divided by ℓ² is the first expression. -/
theorem window_limits {P ℓ : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hP : Tendsto P atTop atTop)
    (scale : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A))
    (C : ℝ≥0) {phi : ℝ → ℝ} (adm : AdmissiblePinchingFunction phi) :
    Tendsto (fun n => (theta C / (3 * P n)) / (ℓ n) ^ 2) atTop (𝓝 (theta C / (3 * A))) ∧
    Tendsto (fun n => (3 * P n + phi (12 * P n) + phi 0) * (ℓ n) ^ 2)
      atTop (𝓝 (3 * A)) := by
  have h12 : Tendsto (fun n => 12 * P n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hP
  have relative : Tendsto (fun n => phi (12 * P n) / P n) atTop (𝓝 0) := by
    have small := (adm.quotientTendsto.comp h12).mul_const 12
    have result : Tendsto (fun n => (phi (12 * P n) / (12 * P n)) * 12) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using small
    apply result.congr'
    filter_upwards [hP.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have bound : Tendsto (fun n => 3 + phi (12 * P n) / P n + phi 0 / P n) atTop (𝓝 3) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (3:ℝ))).add relative).add
        ((tendsto_const_nhds (x := phi 0)).div_atTop hP)
  constructor
  · have corr := (tendsto_const_nhds (x := theta C)).div
      (scale.const_mul 3) (mul_ne_zero (by norm_num) hA.ne')
    apply corr.congr (fun n => ?_)
    change theta C / (3 * (P n * (ℓ n) ^ 2)) = theta C / (3 * P n) / (ℓ n) ^ 2
    rw [div_div, mul_assoc]
  · apply (bound.mul scale).congr'
    filter_upwards [hP.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']

/-- If every surgical radius is at most h and h/ℓ tends to zero, eventually
every surgical curvature height is at least 12P. The estimate is uniform
over any number of recent surgeries or cap charts. -/
theorem eventually_fine_cutoff_heights {P ℓ h : ℕ → ℝ} {A : ℝ}
    (length : ∀ n, 0 < ℓ n)
    (scale : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A))
    (fine : Tendsto (fun n => h n / ℓ n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ S : ℝ, 0 < S → 1 / Real.sqrt S ≤ h n → 12 * P n ≤ S := by
  have vanishes : Tendsto (fun n => 12 * P n * (h n) ^ 2) atTop (𝓝 0) := by
    have limit := (scale.mul (fine.pow 2)).const_mul 12
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at limit
    apply limit.congr (fun n => ?_)
    field_simp [(length n).ne']
  filter_upwards [vanishes.eventually (eventually_lt_nhds zero_lt_one)] with n hn
  intro S hS hr
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hh : 0 < h n := (one_div_pos.mpr hs).trans_le hr
  have hsquare : 1 ≤ (h n) ^ 2 * S := by
    have h1 := (div_le_iff₀ hs).mp hr
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
    simpa only [one_pow, mul_pow, Real.sq_sqrt hS.le] using h2
  have bound : (12 * P n) * (h n) ^ 2 ≤ S * (h n) ^ 2 := by
    linarith [mul_comm S ((h n) ^ 2)]
  exact le_of_mul_le_mul_right bound (sq_pos_of_pos hh)

end RicciFlow.Book.NeckTrace
