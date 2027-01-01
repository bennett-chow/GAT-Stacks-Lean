/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Derivatives along the two inclusions into a product manifold -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold
open scoped Manifold

variable {𝕜 E F V H K M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F K}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

/-- A partial derivative along the first factor is the derivative along its inclusion. -/
theorem mvfderiv_prod_mk_left {u : M × N → V} {x : M × N}
    (hu : MDifferentiableAt (I.prod J) 𝓘(𝕜, V) u x) (v : TangentSpace I x.1) :
    mvfderiv I (fun p => u (p, x.2)) x.1 v = mvfderiv (I.prod J) u x (v, 0) := by
  have hc := mvfderiv_comp_apply (I := I.prod J) (I' := I)
    (f := fun p : M => (p, x.2)) (g := u) x.1 hu
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
  have hd : mfderiv I (I.prod J) (fun p : M => (p, x.2)) x.1 v =
      ((v, 0) : TangentSpace (I.prod J) x) := by
    have hp := congrArg (fun A => A v)
      (mfderiv_prodMk (I := I) (I' := I) (I'' := J)
        (f := fun p : M => p) (g := fun _ : M => x.2)
        (x := x.1) mdifferentiableAt_id mdifferentiableAt_const)
    apply hp.trans
    change (mfderiv I I id x.1 v, mfderiv I J (fun _ : M => x.2) x.1 v) = (v, 0)
    rw [mfderiv_id, mfderiv_const]
    rfl
  rw [hd] at hc
  exact hc

/-- A partial derivative along the second factor is the derivative along its inclusion. -/
theorem mvfderiv_prod_mk_right {u : M × N → V} {x : M × N}
    (hu : MDifferentiableAt (I.prod J) 𝓘(𝕜, V) u x) (v : TangentSpace J x.2) :
    mvfderiv J (fun q => u (x.1, q)) x.2 v = mvfderiv (I.prod J) u x (0, v) := by
  have hc := mvfderiv_comp_apply (I := I.prod J) (I' := J)
    (f := fun q : N => (x.1, q)) (g := u) x.2 hu
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) v
  have hd : mfderiv J (I.prod J) (fun q : N => (x.1, q)) x.2 v =
      ((0, v) : TangentSpace (I.prod J) x) := by
    have hp := congrArg (fun A => A v)
      (mfderiv_prodMk (I := J) (I' := I) (I'' := J)
        (f := fun _ : N => x.1) (g := fun q : N => q)
        (x := x.2) mdifferentiableAt_const mdifferentiableAt_id)
    apply hp.trans
    change (mfderiv J I (fun _ : N => x.1) x.2 v, mfderiv J J id x.2 v) = (0, v)
    rw [mfderiv_const, mfderiv_id]
    rfl
  rw [hd] at hc
  exact hc
