/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowTwoPointKernel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Finite two-point kernel scaling from the infinitesimal law -/
noncomputable section
open Set Bamler Bamler.MetricFlow
namespace RicciFlow.VolumeDichotomy
universe u

/-- Integrate the infinitesimal two-point kernel law in dimension four. On regular
trajectories the two partial derivatives already include the spatial transport at their
respective poles. Only the points with equal dilation parameter are tested. -/
theorem regular_kernel_dilation_weight_of_two_point_derivatives {I : Set ℝ}
    (F : MetricFlow.{u} I) (later earlier : ℝ → F.SpaceTime) {s t : ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (connected : IsPreconnected J) :
    let K (p : ℝ × ℝ) := F.regularPartHeatKernel (later p.1) (earlier p.2)
    (∀ r ∈ J, DifferentiableAt ℝ K (r*t,r*s)) →
    (∀ r ∈ J, (-(r*t))*deriv (fun v => K (v,r*s)) (r*t) +
      (-(r*s))*deriv (fun v => K (r*t,v)) (r*s) = 2*K (r*t,r*s)) →
    ∀ a ∈ J, ∀ b ∈ J, a^2*K (a*t,a*s) = b^2*K (b*t,b*s) := by
  intro K diff law
  have fixed (r : ℝ) (hr : r ∈ J) : HasDerivAt (fun v : ℝ => v^2*K (v*t,v*s)) 0 r := by
    let D := fderiv ℝ K (r*t,r*s)
    have hD : HasFDerivAt K D (r*t,r*s) := (diff r hr).hasFDerivAt
    have one : HasDerivAt (fun v : ℝ => (v,r*s)) (1,0) (r*t) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have two : HasDerivAt (fun v : ℝ => (r*t,v)) (0,1) (r*s) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have dl : HasDerivAt (fun v => K (v,r*s)) (D (1,0)) (r*t) :=
      hD.comp_hasDerivAt (f := fun v => (v,r*s)) (r*t) one
    have de : HasDerivAt (fun v => K (r*t,v)) (D (0,1)) (r*s) :=
      hD.comp_hasDerivAt (f := fun v => (r*t,v)) (r*s) two
    have path : HasDerivAt (fun v : ℝ => (v*t,v*s)) (t,s) r := by
      simpa using ((hasDerivAt_id r).mul_const t).prodMk ((hasDerivAt_id r).mul_const s)
    have dk : HasDerivAt (fun v => K (v*t,v*s)) (D (t,s)) r :=
      hD.comp_hasDerivAt (f := fun v => (v*t,v*s)) r path
    have split : D (t,s) = t*D (1,0)+s*D (0,1) := by
      have vector : (t,s) = t • ((1,0) : ℝ × ℝ) + s • ((0,1) : ℝ × ℝ) := by ext <;> simp
      calc
        D (t,s) = D (t • (1,0) + s • (0,1)) := congrArg D vector
        _ = _ := by rw [map_add,map_smul,map_smul]; rfl
    have src := law r hr
    rw [dl.deriv,de.deriv] at src
    apply (((hasDerivAt_id r).pow 2).mul dk).congr_deriv
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,split]
    linear_combination -r*src
  exact fun _ ha _ hb => hJ.is_const_of_deriv_eq_zero connected
    (fun r hr => (fixed r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (fixed r hr).deriv) ha hb

end RicciFlow.VolumeDichotomy
