import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.LieMetric

/-! Two-sided metric first variation for the diffeomorphisms of a complete autonomous flow. -/
noncomputable section
open Set Manifold Filter Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Analysis.ODE Geometry.Riemannian.Variation PDE.DeTurck
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

/-- Along a complete smooth autonomous flow the derivative of each pulled-back metric
pairing equals the Lie derivative at every signed time. -/
theorem hasDerivAt_curveAt_metric_pairing (g : SmoothRiemannianMetric (𝓡 4) M)
    (X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : M → Type _)⟯)
    (H : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (x : M) (v w : TangentSpace (𝓡 4) x) (t : ℝ) :
    let F := curveAtDiffeomorph X X.contMDiff H
    HasDerivAt (fun s => g.inner (F s x) (mfderiv (𝓡 4) (𝓡 4) (F s) x v)
      (mfderiv (𝓡 4) (𝓡 4) (F s) x w))
      (lieDerivMetric g X (F t x) (mfderiv (𝓡 4) (𝓡 4) (F t) x v)
        (mfderiv (𝓡 4) (𝓡 4) (F t) x w)) t := by
  let F := curveAtDiffeomorph X X.contMDiff H
  let P := fun s => g.inner (F s x) (mfderiv (𝓡 4) (𝓡 4) (F s) x v)
    (mfderiv (𝓡 4) (𝓡 4) (F s) x w)
  let φ := fun s => F ((t - 1) + s)
  have hj : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × M => φ q.1 q.2) :=
    (contMDiff_curveAt X X.contMDiff H).comp
      ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hd (y : M) (s : ℝ) : HasMFDerivAt 𝓘(ℝ) (𝓡 4) (fun a => φ a y) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ s y))) := by
    have he : (fun a => φ a y) = curveAt X H (curveAt X H y (t - 1)) := funext fun a =>
      curveAt_add X (X.contMDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) H y (t - 1) a
    have he₁ : φ s y = curveAt X H (curveAt X H y (t - 1)) s := congrFun he s
    rw [he,he₁]
    exact curveAt_integralCurve X H _ s
  have hh := flow_metric_pairing_hasDerivWithinAt g (fun _ => X) 2 φ
    (fun y s _ => (hd y s).hasMFDerivWithinAt) hj.contMDiffOn 1 (by constructor <;> norm_num) x v w
  have hh' := hh.hasDerivAt (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h1 : (t - 1) + 1 = t := by ring
  change HasDerivAt (fun a => P ((t - 1) + a)) _ 1 at hh'
  change HasDerivAt P _ t
  have hcomp := hh'.comp_of_eq t (((hasDerivAt_id t).sub_const (t - 1))) (by dsimp; ring)
  have he : φ 1 = F t := congrArg F h1
  rw [he] at hcomp
  simpa only [Function.comp_def,id_eq,mul_one,add_sub_cancel] using hcomp

end DifferentialGeometry.FourManifold
