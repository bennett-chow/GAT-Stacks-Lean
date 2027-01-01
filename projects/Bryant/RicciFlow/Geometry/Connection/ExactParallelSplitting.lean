/-
Copyright 2026 The DifferentialGeometry contributors
Adapted for the Bryant spherical-end project by Bennett Chow (Codex-assisted).
SPDX-License-Identifier: Apache-2.0
See LICENSE-DifferentialGeometry.txt in this directory.

Modified from DifferentialGeometry/Geometry/Connection/GlobalParallelLineSplitting.lean
at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342. The primitive is given
and the conclusion retains the connected factor with its complete slice metric.
-/
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineSplitting

/-! # Global splitting for an exact parallel unit direction

The proof uses the unit-speed complete flow and the level of the supplied
primitive through a specified point. This is the form of the splitting
argument that applies to a single-valued limit of steady potentials.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry
universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

private theorem mfderiv_globalIntegralCurve_joint_apply
    [CompleteSpace E]
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (t : ℝ) (x : M) (r : ℝ) (v : TangentSpace I x) :
    (mfderiv (𝓘(ℝ, ℝ).prod I) I
      (fun p : ℝ × M =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1) (t, x))
      (show TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) from (r, v)) =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) +
          (mfderiv I I
            (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v := by
  let Phi : ℝ × M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1
  have hPhi : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Phi :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hPhiMD : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Phi (t, x) :=
    (hPhi (t, x)).mdifferentiableAt (by simp)
  have htime :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => Phi (u, x)) t) r =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) := by
    have hcurve :=
      DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X hcomplete x t
    rw [hcurve.mfderiv]
    rfl
  change (mfderiv (𝓘(ℝ, ℝ).prod I) I Phi (t, x))
      (show TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) from (r, v)) = _
  rw [mfderiv_prod_eq_add_apply hPhiMD, htime]

private theorem mfderiv_globalIntegralCurve_product_apply
    [CompleteSpace E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (Y : N → M) (hY : ContMDiff J I ∞ Y)
    (y : N) (t : ℝ) (u : TangentSpace J y) (r : ℝ) :
    (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
      (fun z : N × ℝ =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (Y z.1) z.2) (y, t))
      (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (Y y) t) +
          (mfderiv I I
            (fun z : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete z t) (Y y))
            ((mfderiv J I Y y) u) := by
  let Phi : ℝ × M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1
  let input : N × ℝ → ℝ × M := fun z => (z.2, Y z.1)
  have hPhi : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Phi :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hinput : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞ input :=
    contMDiff_snd.prodMk (hY.comp contMDiff_fst)
  have hPhiMD : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Phi (t, Y y) :=
    (hPhi (t, Y y)).mdifferentiableAt (by simp)
  have hinputMD : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod I) input (y, t) :=
    (hinput (y, t)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp
    (I := J.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I)
    (f := input) (g := Phi) (y, t) hPhiMD hinputMD
  have hinputApply :
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t))
          (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) =
        (r, (mfderiv J I Y y) u) := by
    have hYProdMD : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I
        (fun z : N × ℝ => Y z.1) (y, t) :=
      ((hY.comp contMDiff_fst) (y, t)).mdifferentiableAt (by simp)
    have hderiv :
        mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t) =
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
            (fun z : N × ℝ => z.2) (y, t)).prod
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
            (fun z : N × ℝ => Y z.1) (y, t)) :=
      mfderiv_prodMk mdifferentiableAt_snd
        hYProdMD
    rw [hderiv]
    apply Prod.ext
    · rw [mfderiv_snd]
      rfl
    · have hYcomp :
          mfderiv (J.prod 𝓘(ℝ, ℝ)) I
              (fun z : N × ℝ => Y z.1) (y, t) =
            (mfderiv J I Y y).comp
              (mfderiv (J.prod 𝓘(ℝ, ℝ)) J (fun z : N × ℝ => z.1) (y, t)) :=
        mfderiv_comp (y, t)
          ((hY y).mdifferentiableAt (by simp)) mdifferentiableAt_fst
      rw [hYcomp, mfderiv_fst]
      rfl
  change (mfderiv (J.prod 𝓘(ℝ, ℝ)) I (Phi ∘ input) (y, t))
      (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) = _
  rw [hcomp]
  change (mfderiv (𝓘(ℝ, ℝ).prod I) I Phi (t, Y y))
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r))) = _
  rw [hinputApply]
  exact mfderiv_globalIntegralCurve_joint_apply
    X hcomplete t (Y y) r ((mfderiv J I Y y) u)

private theorem globalIntegralCurve_metric_pairing_eq
    [CompleteSpace E]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hdf : ∀ x, ∀ v : TangentSpace I x,
      mvfderiv (I := I) f x v = g.inner x (X x) v)
    (hunit : ∀ x, g.inner x (X x) (X x) = 1)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t)
        (X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t))
        ((mfderiv I I
          (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v) =
      g.inner x (X x) v := by
  let Phi : M → M := fun y =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t
  have hPhi : ContMDiff I I ∞ Phi := by
    intro y
    exact DifferentialGeometry.Analysis.ODE.contMDiffAt_globalFlow_of_complete
      X X.contMDiff hcomplete t y
  have hPhiMD : MDifferentiableAt I I Phi x :=
    (hPhi x).mdifferentiableAt (by simp)
  have hfMD : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Phi x) :=
    (hf (Phi x)).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply (I := I) (I' := I)
    (f := Phi) (g := f) x hfMD hPhiMD v
  have hfun : (f ∘ Phi) = fun y : M => f y + t := by
    funext y
    exact globalIntegralCurve_potential_eq_add
      g X hcomplete f hf hdf hunit t y
  have heq : mvfderiv (I := I) (f ∘ Phi) x v =
      mvfderiv (I := I) (fun y : M => f y + t) x v := by
    rw [hfun]
  have hrhs :
      mvfderiv (I := I) (fun y : M => f y + t) x v =
        mvfderiv (I := I) f x v := by
    change mvfderiv (I := I) (f + fun _ : M => t) x v = _
    rw [mvfderiv_add
      ((hf x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const]
    simp
  calc
    g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t)
        (X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t))
        ((mfderiv I I
          (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v) =
        mvfderiv (I := I) f (Phi x) ((mfderiv I I Phi x) v) := by
      rw [hdf]
    _ = mvfderiv (I := I) (f ∘ Phi) x v := hcomp.symm
    _ = mvfderiv (I := I) (fun y : M => f y + t) x v := heq
    _ = mvfderiv (I := I) f x v := hrhs
    _ = g.inner x (X x) v := hdf x v

/-- A complete connected manifold with an exact unit parallel field is
globally a product with a line. The zero level is taken after subtracting
the value of the supplied primitive at the chosen point. The direction can
be recovered from the derivative of the product map in the line factor. -/
theorem exists_global_product_of_exact_parallel_unit_section
    {m : ℕ}
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1),
      TangentSpace I⟯)
    (hunit : ∀ x, g.inner x (X x) (X x) = 1)
    (hparallel : ∀ x, ∀ v : TangentSpace I x,
      (LeviCivita (I := I) g) X x v = 0)
    (f0 : M → ℝ) (hf0 : ContMDiff I 𝓘(ℝ, ℝ) ∞ f0)
    (hdf0 : ∀ x, ∀ v : TangentSpace I x, mvfderiv I f0 x v = g.inner x (X x) v)
    (p0 : M) :
    ∃ (f : M → ℝ) (_ : ∀ x, f x = f0 x - f0 p0)
      (_ : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
      (_ : ∀ x, ∀ v : TangentSpace I x,
        mvfderiv (I := I) f x v = g.inner x (X x) v)
      (_ : ∀ x, f x = 0 →
        ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x),
      ∃ hcs : ChartedSpace
          (DifferentialGeometry.Topology.Morse.MorseModel m)
          (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
        let _ := hcs
        ∃ hmanifold : IsManifold
            (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
            (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
          let _ := hmanifold
          ∃ hσ : SigmaCompactSpace
              (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
            let _ := hσ
            ∃ h : SmoothRiemannianMetric
                (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
                (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
              And (RiemannianMetricComplete
                (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) h)
              (∃ F : Diffeomorph
              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
              (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ) M
              (↑(⊤ : ℕ∞) : WithTop ℕ∞),
            And
              (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                  (t : ℝ),
                F (y, t) =
                  DifferentialGeometry.Analysis.ODE.curveAt X
                    (exists_globalIntegralCurve_of_unit_section g hg X hunit)
                    (show M from y.1) t)
              (And
                (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                    (t r : ℝ),
                  (mfderiv
                    ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                      𝓘(ℝ, ℝ)) I
                    (fun z :
                      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                        F z) (y, t))
                    (show TangentSpace
                      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                        𝓘(ℝ, ℝ)) (y, t) from (0, r)) =
                      r • X (F (y, t)))
                (And
                  (ConnectedSpace
                    (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0))
                    (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                        (t : ℝ)
                        (u v : TangentSpace
                          (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) y)
                        (r q : ℝ),
                      g.inner (F (y, t))
                          ((mfderiv
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) I
                            (fun z :
                              DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                                F z) (y, t))
                            (show TangentSpace
                              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                                𝓘(ℝ, ℝ)) (y, t) from (u, r)))
                          ((mfderiv
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) I
                            (fun z :
                              DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                                F z) (y, t))
                            (show TangentSpace
                              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                                𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
                        h.inner y u v + r * q)))) := by
  let f : M → ℝ := fun x => f0 x - f0 p0
  have hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f := by
    exact hf0.sub contMDiff_const
  have hdf : ∀ x, ∀ v : TangentSpace I x,
      mvfderiv (I := I) f x v = g.inner x (X x) v := by
    intro x v
    change mvfderiv (I := I) (f0 - fun _ => f0 p0) x v = _
    rw [mvfderiv_sub
      ((hf0 x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero, hdf0]
  have hreg : ∀ x, f x = 0 →
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    intro x _ hx
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hx
    have hxX := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (X x)) hx
    change mvfderiv (I := I) f x (X x) = 0 at hxX
    rw [hdf x (X x), hunit x] at hxX
    norm_num at hxX
  let hcs := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace
    I f 0 hf hreg
  let _ := hcs
  have hmanifold : IsManifold
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0) :=
    DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold
      I f 0 hf hreg
  let _ := hmanifold
  have hclosed : IsClosed {x : M | f x = 0} :=
    isClosed_eq hf.continuous continuous_const
  let hσ : SigmaCompactSpace
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0) :=
    hclosed.sigmaCompactSpace
  let _ := hσ
  refine ⟨f, fun _ => rfl, hf, hdf, hreg, hcs, hmanifold, hσ, ?_⟩
  let hcomplete := exists_globalIntegralCurve_of_unit_section g hg X hunit
  let forward :
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ → M :=
    fun p => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.1.1 p.2
  have hflowPotential : ∀ t x,
      f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) = f x + t := by
    intro t x
    exact globalIntegralCurve_potential_eq_add
      g X hcomplete f hf hdf hunit t x
  let backward : M →
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ :=
    fun p =>
      (⟨DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p), by
        rw [hflowPotential]
        ring⟩, f p)
  have hX1 : CMDiff 1
      (fun x : M => (⟨x, X x⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by norm_num)
  have hleft : ∀ p, backward (forward p) = p := by
    rintro ⟨y, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change DifferentialGeometry.Analysis.ODE.curveAt X hcomplete
          (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
          (-f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)) = y.1
      rw [hflowPotential t y.1, y.2]
      simp only [zero_add]
      rw [← DifferentialGeometry.Analysis.ODE.curveAt_add X hX1 hcomplete]
      simpa using DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete y.1
    · change f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) = t
      rw [hflowPotential t y.1, y.2, zero_add]
  have hright : ∀ p, forward (backward p) = p := by
    intro p
    change DifferentialGeometry.Analysis.ODE.curveAt X hcomplete
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)) (f p) = p
    rw [← DifferentialGeometry.Analysis.ODE.curveAt_add X hX1 hcomplete]
    simpa using DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete p
  have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1) := by
    let _ : CompleteSpace
        (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) :=
      FiniteDimensional.complete ℝ
        (DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
    exact DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hinclusion : ContMDiff
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 => y.1) :=
    DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion
      I f 0 hf hreg
  have hforward : ContMDiff
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) forward := by
    have hinput : ContMDiff
        ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod I) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
          (p.2, p.1.1)) :=
      contMDiff_snd.prodMk (hinclusion.comp contMDiff_fst)
    exact hflow.comp hinput
  let base : M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)
  have hbase : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) base := by
    have hinput : ContMDiff I (𝓘(ℝ, ℝ).prod I)
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => (-f p, p)) :=
      hf.neg.prodMk contMDiff_id
    exact hflow.comp hinput
  have hbaseLevel : ∀ p, f (base p) = 0 := by
    intro p
    change f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)) = 0
    rw [hflowPotential]
    ring
  have hbaseFactor : ContMDiff I
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : M =>
        (⟨base p, hbaseLevel p⟩ :
          DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)) :=
    DifferentialGeometry.Topology.Morse.contMDiff_levelSet_factor
      I f 0 hf hreg base hbase hbaseLevel
  have hbackward : ContMDiff I
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) backward := by
    exact hbaseFactor.prodMk hf
  let e :
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ ≃ M :=
    { toFun := forward
      invFun := backward
      left_inv := hleft
      right_inv := hright }
  let F : Diffeomorph
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ) M
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    { toEquiv := e
      contMDiff_toFun := hforward
      contMDiff_invFun := hbackward }
  let G := Diffeomorph.pullbackMetricCross g F
  let h := G.sliceFst 0
  have hGcomplete : RiemannianMetricComplete
      (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) G :=
    RiemannianMetricComplete.pullbackCross g F hg
  have hhcomplete : RiemannianMetricComplete
      (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) h :=
    RiemannianMetricComplete.sliceFst G 0 hGcomplete
  refine ⟨h, hhcomplete, F, ?_, ?_, ?_, ?_⟩
  · intro y t
    rfl
  · intro y t r
    let J := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)
    let inclusion :
        DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 → M :=
      fun z => z.1
    have hdirection := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t 0 r
    have hzero : (mfderiv J I inclusion y) 0 = 0 :=
      map_zero (mfderiv J I inclusion y)
    rw [hzero, map_zero, add_zero] at hdirection
    exact hdirection
  · let p : M → DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 :=
      fun x => (F.symm x).1
    have hp : Function.Surjective p := by
      intro y
      exact ⟨F (y, 0), by simp [p]⟩
    exact hp.connectedSpace (continuous_fst.comp F.toHomeomorph.symm.continuous)
  · intro y t u v r q
    let J := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)
    let inclusion :
        DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 → M :=
      fun z => z.1
    let Phi : M → M := fun z =>
      DifferentialGeometry.Analysis.ODE.curveAt X hcomplete z t
    let du : TangentSpace I y.1 := (mfderiv J I inclusion y) u
    let dv : TangentSpace I y.1 := (mfderiv J I inclusion y) v
    let z : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
    let A : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      (mfderiv I I Phi y.1) du
    let B : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      (mfderiv I I Phi y.1) dv
    have hinclusionMD : MDifferentiableAt J I inclusion y :=
      (hinclusion y).mdifferentiableAt (by simp)
    have hfMD : MDifferentiableAt I 𝓘(ℝ, ℝ) f y.1 :=
      (hf y.1).mdifferentiableAt (by simp)
    have hchainU := mvfderiv_comp_apply (I := I) (I' := J)
      (f := inclusion) (g := f) y hfMD hinclusionMD u
    have hchainV := mvfderiv_comp_apply (I := I) (I' := J)
      (f := inclusion) (g := f) y hfMD hinclusionMD v
    have hlevelU : mvfderiv (I := J) (f ∘ inclusion) y u = 0 := by
      have hfun : (f ∘ inclusion) = fun _ => (0 : ℝ) := by
        funext w
        exact w.2
      rw [hfun, mvfderiv_const]
      rfl
    have hlevelV : mvfderiv (I := J) (f ∘ inclusion) y v = 0 := by
      have hfun : (f ∘ inclusion) = fun _ => (0 : ℝ) := by
        funext w
        exact w.2
      rw [hfun, mvfderiv_const]
      rfl
    rw [hchainU] at hlevelU
    rw [hchainV] at hlevelV
    have horthU : g.inner y.1 (X y.1) du = 0 := by
      rw [← hdf]
      exact hlevelU
    have horthV : g.inner y.1 (X y.1) dv = 0 := by
      rw [← hdf]
      exact hlevelV
    have hpair :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A B =
          g.inner y.1 du dv := by
      exact globalIntegralCurve_inner_eq_of_parallel_section
        g X hcomplete hparallel t y.1 du dv
    have hzA :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z A = 0 := by
      have hpairing := globalIntegralCurve_metric_pairing_eq
        g X hcomplete f hf hdf hunit t y.1 du
      simpa [z, A, Phi] using hpairing.trans horthU
    have hzB :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z B = 0 := by
      have hpairing := globalIntegralCurve_metric_pairing_eq
        g X hcomplete f hf hdf hunit t y.1 dv
      simpa [z, B, Phi] using hpairing.trans horthV
    have hAz :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A z = 0 := by
      rw [g.symm]
      exact hzA
    have hunitFlow :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z z = 1 := by
      exact hunit _
    have hdu := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t u r
    have hdv := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t v q
    change g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)))
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
      h.inner y u v + r * q
    rw [hdu, hdv]
    change g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
      (r • z + A) (q • z + B) = _
    have hexpand :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
            (r • z + A) (q • z + B) =
          r * q * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z z +
            r * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z B +
            q * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A z +
            g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A B := by
      simp [smul_eq_mul]
      ring
    have hh : h.inner y u v = g.inner y.1 du dv := by
      have hflowZero :
          (fun w : M =>
            DifferentialGeometry.Analysis.ODE.curveAt X hcomplete w 0) = id := by
        funext w
        exact DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete w
      have hduZero := mfderiv_globalIntegralCurve_product_apply
        X hcomplete inclusion hinclusion y 0 u 0
      have hdvZero := mfderiv_globalIntegralCurve_product_apply
        X hcomplete inclusion hinclusion y 0 v 0
      calc
        h.inner y u v =
            G.inner (y, 0)
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0)) := by
          exact SmoothRiemannianMetric.sliceFst_inner G 0 y u v
        _ = g.inner (F (y, 0))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun w => F w) (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0)))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun w => F w) (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))) := by
          exact Diffeomorph.pullbackMetricCross_inner g F (y, 0)
            (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0))
            (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))
        _ = g.inner y.1 du dv := by
          change g.inner
            (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 0)
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0)))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))) =
              g.inner y.1 du dv
          rw [hduZero, hdvZero, hflowZero, mfderiv_id]
          simp only [zero_smul, zero_add]
          rw [DifferentialGeometry.Analysis.ODE.curveAt_zero]
          rfl
    rw [hexpand, hunitFlow, hzB, hAz, hpair, hh]
    ring

end RicciFlow.Geometry
