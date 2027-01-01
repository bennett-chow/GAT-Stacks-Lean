import Mathlib.Analysis.Calculus.Deriv.Inv
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality

/-!
# Flows of vector fields

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

For complete fields, relatedness is equivalent to intertwining the flows.
The separate scalar example records the domain restrictions on a local flow.
-/

noncomputable section
open Bundle Manifold Set Function DifferentialGeometry.Analysis.ODE
open scoped Manifold Topology ContDiff

namespace SmoothFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : ∀ x : M, TangentSpace I x}
  (h : ∀ p, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve γ X)

theorem start (p : M) : curveAt X h p 0 = p :=
  curveAt_zero X h p

theorem orbit (p : M) : IsMIntegralCurve (curveAt X h p) X :=
  curveAt_integralCurve X h p

section Global
variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

theorem restart (hX : CMDiff 1 (T% X)) (p : M) (s t : ℝ) :
    curveAt X h (curveAt X h p s) t = curveAt X h p (s + t) :=
  (curveAt_add X hX h p s t).symm

theorem undo (hX : CMDiff 1 (T% X)) (p : M) (t : ℝ) :
    curveAt X h (curveAt X h p t) (-t) = p := by
  rw [restart h hX, add_neg_cancel, start]

theorem time_bijective (hX : CMDiff 1 (T% X)) (t : ℝ) :
    Bijective (fun x => curveAt X h x t) := by
  refine ⟨curveAt_injective X hX h t, fun y => ⟨curveAt X h y (-t), ?_⟩⟩
  simpa only [neg_neg] using undo h hX y (-t)

variable [FiniteDimensional ℝ E]

theorem smooth (hX : CMDiff ∞ (T% X)) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => curveAt X h z.2 z.1) :=
  contMDiff_curveAt X hX h

theorem inverse (hX : CMDiff ∞ (T% X)) (t : ℝ) :
    (curveAtDiffeomorph X hX h t).symm = curveAtDiffeomorph X hX h (-t) :=
  curveAtDiffeomorph_symm X hX h t

theorem composition (hX : CMDiff ∞ (T% X)) (s t : ℝ) :
    (curveAtDiffeomorph X hX h s).trans (curveAtDiffeomorph X hX h t) =
      curveAtDiffeomorph X hX h (s + t) :=
  (curveAtDiffeomorph_add X hX h s t).symm

theorem complete_of_compact_support (hX : CMDiff ∞ (T% X)) (hK : IsCompact (tsupport X)) :
    ∀ p, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve γ X := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact exists_globalIntegralCurve_of_compactSupport X hX hK

theorem complete_of_compact [CompactSpace M] (hX : CMDiff ∞ (T% X)) :
    ∀ p, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve γ X :=
  complete_of_compact_support hX (isClosed_tsupport X).isCompact

end Global

section Compare

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : M → N} {Y : ∀ y : N, TangentSpace J y}
  (k : ∀ q, ∃ η : ℝ → N, η 0 = q ∧ IsMIntegralCurve η Y)

theorem recover {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hF : MDifferentiableAt I J F (γ 0)) (he : IsMIntegralCurve (F ∘ γ) Y) :
    mfderiv I J F (γ 0) (X (γ 0)) = Y (F (γ 0)) := by
  have hh := mfderiv_comp (0 : ℝ) hF (hγ 0).mdifferentiableAt
  rw [(he 0).mfderiv, (hγ 0).mfderiv] at hh
  have ev := DFunLike.congr_fun hh (1 : ℝ)
  change (1 : ℝ) • Y (F (γ 0)) = mfderiv I J F (γ 0) ((1 : ℝ) • X (γ 0)) at ev
  rw [one_smul, one_smul] at ev
  exact ev.symm

theorem related_of_intertwines (hF : MDifferentiable I J F)
    (he : ∀ p t, F (curveAt X h p t) = curveAt Y k (F p) t) (p : M) :
    mfderiv I J F p (X p) = Y (F p) := by
  have hc : IsMIntegralCurve (F ∘ curveAt X h p) Y := by
    have eq : F ∘ curveAt X h p = curveAt Y k (F p) := funext (he p)
    rw [eq]
    exact orbit k (F p)
  have hrel := recover (orbit h p) (hF _) hc
  rw [start] at hrel
  exact hrel

variable [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]

theorem intertwines (hY : CMDiff 1 (T% Y)) (hF : MDifferentiable I J F)
    (hr : ∀ p, mfderiv I J F p (X p) = Y (F p)) (p : M) (t : ℝ) :
    F (curveAt X h p t) = curveAt Y k (F p) t := by
  have hc : IsMIntegralCurve (F ∘ curveAt X h p) Y :=
    isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (((orbit h p).isMIntegralCurveOn univ).map (fun _ _ => hF _) (fun _ _ => hr _))
  have he := integralCurve_eq_of_agree_zero Y hY hc (orbit k (F p)) (by
    rw [Function.comp_apply, start, start])
  exact congrFun he t

theorem related_iff (hY : CMDiff 1 (T% Y)) (hF : MDifferentiable I J F) :
    (∀ p, mfderiv I J F p (X p) = Y (F p)) ↔
      ∀ p t, F (curveAt X h p t) = curveAt Y k (F p) t :=
  ⟨intertwines h k hY hF, related_of_intertwines h k hF⟩

end Compare

section Transport
variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E]

theorem preserves_generator (hX : CMDiff ∞ (T% X)) (s : ℝ) (p : M) :
    mfderiv I I (fun q => curveAt X h q s) p (X p) = X (curveAt X h p s) := by
  have hd : MDifferentiable I I (fun q => curveAt X h q s) :=
    (curveAtDiffeomorph X hX h s).contMDiff_toFun.mdifferentiable (by simp)
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  apply related_of_intertwines h h hd _ p
  intro q t
  rw [restart h hX1, restart h hX1, add_comm]

theorem invariant_iff_commute {Y : ∀ x : M, TangentSpace I x}
    (k : ∀ q, ∃ η : ℝ → M, η 0 = q ∧ IsMIntegralCurve η Y)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff 1 (T% Y)) :
    (∀ s p, mfderiv I I (fun q => curveAt X h q s) p (Y p) = Y (curveAt X h p s)) ↔
    (∀ s p t, curveAt X h (curveAt Y k p t) s = curveAt Y k (curveAt X h p s) t) := by
  refine forall_congr' fun s => ?_
  have hd : MDifferentiable I I (fun q => curveAt X h q s) :=
    (curveAtDiffeomorph X hX h s).contMDiff_toFun.mdifferentiable (by simp)
  exact related_iff k k hY hd

end Transport


section Example

/-- Time t from the initial value a, used only on the side of the pole containing zero. -/
def squareFlow (t a : ℝ) : ℝ := a / (1 - a * t)

variable {a s t : ℝ}

theorem shift_factor (hs : 0 < 1 - a * s) :
    1 - squareFlow s a * t = (1 - a * (s + t)) / (1 - a * s) := by
  unfold squareFlow
  field_simp [hs.ne']
  ring

theorem shift_domain (hs : 0 < 1 - a * s) :
    0 < 1 - squareFlow s a * t ↔ 0 < 1 - a * (s + t) := by
  rw [shift_factor hs, div_pos_iff_of_pos_right hs]

theorem square_restart (hs : 0 < 1 - a * s) (ht : 0 < 1 - a * (s + t)) :
    squareFlow t (squareFlow s a) = squareFlow (s + t) a := by
  rw [squareFlow, shift_factor hs]
  unfold squareFlow
  field_simp [hs.ne', ht.ne']

theorem square_undo (hs : 0 < 1 - a * s) :
    0 < 1 - squareFlow s a * (-s) ∧ squareFlow (-s) (squareFlow s a) = a := by
  have ht : 0 < 1 - a * (s + -s) := by simp
  exact ⟨(shift_domain hs).mpr ht, by rw [square_restart hs ht]; simp [squareFlow]⟩

theorem initial_derivative (ht : 0 < 1 - a * t) :
    HasDerivAt (squareFlow t) (1 / (1 - a * t) ^ 2) a := by
  unfold squareFlow
  have hd := (hasDerivAt_id' a).div (((hasDerivAt_id' a).mul_const t).const_sub 1) ht.ne'
  convert hd using 1
  ring

end Example

end SmoothFlows
