module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Components
public import DifferentialGeometry.Geometry.Operator.LichnerowiczLaplacian
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-!
# Anderson--Chow pinching algebra for the linearized Ricci flow

This file formalizes the algebraic core of the three-dimensional Anderson--Chow
pinching estimate for the Lichnerowicz heat equation, and its use in the
manuscript's Lemma `lem:ac-uniform-start` (`paper/generic-type-i.tex:13202-13245`).

The main results are:

* the three-dimensional curvature identity
  `Rm(h,h) = 2 (tr h) <Ric,h> - 2 <Ric,h^2> - (R/2) ((tr h)^2 - |h|^2)`
  in an orthonormal basis (`rmQuadratic_eq_curvatureQuadratic`), where
  `Rm(h,h)` is the quadratic form of DGprod's `curvatureContraction`;
* the pointwise manifold version of that identity
  (`andersonChow_pointwise_manifold`);
* the traceless-Ricci case of Anderson--Chow's Lemma 5
  (`andersonChow_ineq_traceless`);
* the algebraic cancellation of the Ricci endomorphism terms in the evolution
  of `|h|^2` (`lichnerowicz_norm_cancellation`);
* the completed-square algebra for the quotient `q = |h|^2 / d^2`
  (`quotient_evolution_identity`) and the reaction bound following from
  Anderson--Chow's inequality (`quotient_reaction_bound`).

The full algebraic inequality for arbitrary symmetric Ricci tensors, the
manifold-level evolution identities, and the global maximum-principle bound are
not formalized here; see `the project notes` for the exact status.  All evolution
lemmas use one convention, the Anderson--Chow/manuscript one with curvature
reaction `+4Q`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Manifold

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Lichnerowicz

namespace DifferentialGeometry.RicciFlow.Linearized

/-- The Kronecker delta on `Fin 3`. -/
def delta3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Sum of the entries of a `3 × 3` matrix. -/
def entryInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Trace of a `3 × 3` matrix. -/
def matTrace (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i : Fin 3, A i i

/-- Symmetry of a `3 × 3` matrix. -/
def IsSymm3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ i j : Fin 3, A i j = A j i

/-- The Anderson--Chow curvature quadratic form, written in terms of the Ricci tensor
and the scalar curvature. -/
def curvatureQuadratic (Ric h : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * matTrace h * entryInner Ric h - 2 * entryInner Ric (h * h) -
    (1 / 2) * matTrace Ric * ((matTrace h) ^ 2 - entryInner h h)

/-- The Riemann tensor of a three-dimensional metric reconstructed from its Ricci tensor
in an orthonormal basis.  The index convention is `R_{i j k l}`. -/
def rm3 (Ric : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) : ℝ :=
  Ric i k * delta3 j l - Ric j k * delta3 i l - Ric i l * delta3 j k +
      Ric j l * delta3 i k -
    (matTrace Ric / 2) * (delta3 i k * delta3 j l - delta3 j k * delta3 i l)

/-- Curvature action on symmetric two-tensors: `(Rm h)_{i j} = R_{i k j l} h^{k l}`. -/
def curvatureAction (Ric h : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, rm3 Ric i k j l * h k l

/-- The quadratic form `Rm(h,h) = R_{i k j l} h^{i j} h^{k l}`. -/
def rmQuadratic (Ric h : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, curvatureAction Ric h i j * h i j

/-- In an orthonormal basis, the Riemann quadratic form reconstructed from the
Ricci tensor equals the Anderson--Chow curvature expression. -/
theorem rmQuadratic_eq_curvatureQuadratic (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (hRic : IsSymm3 Ric) (hh : IsSymm3 h) :
    rmQuadratic Ric h = curvatureQuadratic Ric h := by
  have h01 : Ric 0 1 = Ric 1 0 := hRic 0 1
  have h02 : Ric 0 2 = Ric 2 0 := hRic 0 2
  have h12 : Ric 1 2 = Ric 2 1 := hRic 1 2
  have g01 : h 0 1 = h 1 0 := hh 0 1
  have g02 : h 0 2 = h 2 0 := hh 0 2
  have g12 : h 1 2 = h 2 1 := hh 1 2
  unfold rmQuadratic curvatureAction rm3 curvatureQuadratic matTrace entryInner delta3
  repeat rw [Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  norm_num
  rw [h01, h02, h12, g01, g02, g12]
  ring


/-- The Anderson--Chow curvature expression vanishes for zero Ricci tensor. -/
theorem curvatureQuadratic_zero_ricci (h : Matrix (Fin 3) (Fin 3) ℝ) :
    curvatureQuadratic 0 h = 0 := by
  simp [curvatureQuadratic, matTrace, entryInner]

/-- The entrywise inner product of a matrix with itself is nonnegative. -/
theorem entryInner_self_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ entryInner A A := by
  unfold entryInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

/-- Anderson--Chow Lemma 5 in the traceless-Ricci case. -/
theorem andersonChow_ineq_traceless (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (_hRic : IsSymm3 Ric) (hTrace : matTrace Ric = 0) :
    0 ≤ entryInner Ric Ric * entryInner h h - matTrace Ric * curvatureQuadratic Ric h := by
  have hQ : curvatureQuadratic Ric h = 2 * matTrace h * entryInner Ric h -
      2 * entryInner Ric (h * h) := by
    simp [curvatureQuadratic, hTrace]
  rw [hQ, hTrace]
  have hnonneg : 0 ≤ entryInner Ric Ric * entryInner h h :=
    mul_nonneg (entryInner_self_nonneg Ric) (entryInner_self_nonneg h)
  nlinarith



section Manifold

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]

/-- Matrix of components of a `(0,2)` tensor in a basis. -/
def tensorCompMatrix {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (h : Tensor02At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => h (vec2 (basis i) (basis j))

/-- Matrix of components of the Ricci tensor in a basis. -/
def ricciCompMatrix {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (Ric : Tensor02At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ricciCompAt basis Ric i j

omit [FiniteDimensional ℝ E] in
/-- The pointwise Anderson--Chow identity on a Riemannian three-manifold, in an
arbitrary orthonormal basis.  The hypothesis `RiemannFromRicci3DTraceDataAt`
records that `Rm04` is the curvature of `g`, that `Ric` is its Ricci trace and
`scalar` its scalar curvature. -/
theorem andersonChow_pointwise_manifold
    {g : SmoothRiemannianMetric I M} {x : M}
    {Ric : Tensor02At (I := I) (M := M) x} {scalar : ℝ}
    {Rm04 : Tensor04At (I := I) (M := M) x}
    {basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)}
    (hdata : RiemannFromRicci3DTraceDataAt g Ric scalar Rm04 basis)
    (h : Tensor02At (I := I) (M := M) x)
    (hh : ∀ i j : Fin 3, h (vec2 (basis i) (basis j)) = h (vec2 (basis j) (basis i))) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        rm04CompAt basis Rm04 i k j l *
          tensorCompMatrix (I := I) (M := M) basis h i j *
            tensorCompMatrix (I := I) (M := M) basis h k l) =
      curvatureQuadratic (ricciCompMatrix (I := I) (M := M) basis Ric)
        (tensorCompMatrix (I := I) (M := M) basis h) := by
  classical
  let RicM : Matrix (Fin 3) (Fin 3) ℝ := ricciCompMatrix (I := I) (M := M) basis Ric
  let hM : Matrix (Fin 3) (Fin 3) ℝ := tensorCompMatrix (I := I) (M := M) basis h
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        rm04CompAt basis Rm04 i k j l * hM i j * hM k l) =
      curvatureQuadratic RicM hM
  have htrace : matTrace RicM = scalar := by
    dsimp [RicM, ricciCompMatrix, matTrace]
    rw [hdata.scalar_trace]
    simp only [standardScalar3, Fin.sum_univ_three]
    rw [hdata.ricci_trace 0 0, hdata.ricci_trace 1 1, hdata.ricci_trace 2 2]
  have hRicSymm : IsSymm3 RicM := by
    intro i j
    dsimp [RicM, ricciCompMatrix]
    rw [hdata.ricci_trace i j, hdata.ricci_trace j i]
    unfold standardRicci3
    have h0 := hdata.curvature_symmetries.block_symm 0 i 0 j
    have h1 := hdata.curvature_symmetries.block_symm 1 i 1 j
    have h2 := hdata.curvature_symmetries.block_symm 2 i 2 j
    linarith
  have hcomp : ∀ i j k l : Fin 3,
      rm04CompAt basis Rm04 i k j l = rm3 RicM i k j l := by
    intro i j k l
    rw [rm04Comp_displayedRiemannFromRicci3D_at (I := I) hdata i k l j]
    simp only [rm3, RicM, ricciCompMatrix, htrace, hdata.ricci_trace,
      delta3, DifferentialGeometry.Geometry.Curvature.delta3]
    ring
  have hquad := rmQuadratic_eq_curvatureQuadratic RicM hM hRicSymm (by
    intro i j
    exact hh i j)
  have hL : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        rm04CompAt basis Rm04 i k j l * hM i j * hM k l) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ k : Fin 3, ∑ l : Fin 3, rm3 RicM i k j l * hM k l) * hM i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [hcomp i j k l]
    ring
  rw [hL]
  exact hquad

/-- The pointwise identity for the actual curvature and Ricci tensor of a smooth
Riemannian metric, with DGprod's sign convention `Ric = -metricRicciAt` and
`R = -metricScalarAt`. -/
theorem andersonChow_pointwise_manifold_metric
    [T2Space M]
    {g : SmoothRiemannianMetric I M} {x : M}
    {basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)}
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (h : Tensor02At (I := I) (M := M) x)
    (hh : ∀ i j : Fin 3, h (vec2 (basis i) (basis j)) = h (vec2 (basis j) (basis i))) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        rm04CompAt basis (metricRm04At (I := I) (M := M) g x) i k j l *
          tensorCompMatrix (I := I) (M := M) basis h i j *
            tensorCompMatrix (I := I) (M := M) basis h k l) =
      curvatureQuadratic
        (fun i j : Fin 3 =>
          -(metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis j))))
        (tensorCompMatrix (I := I) (M := M) basis h) := by
  have hdata := metricRiemannFromRicci3DTraceDataAt (I := I) g x basis horth
  have hmain := andersonChow_pointwise_manifold (I := I) (M := M) hdata h hh
  have hric : ricciCompMatrix (I := I) (M := M) basis
        (-(metricRicciAt (I := I) (M := M) g x)) =
      fun i j : Fin 3 =>
        -(metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis j))) := by
    funext i j
    dsimp [ricciCompMatrix, ricciCompAt]
    have hleft : (-(metricRicciAt (I := I) (M := M) g x))
        (fun a : Fin 2 => basis (if a = 0 then i else j)) =
        -((metricRicciAt (I := I) (M := M) g x)
          (fun a : Fin 2 => basis (if a = 0 then i else j))) := rfl
    change ((-(metricRicciAt (I := I) (M := M) g x))
        (fun a : Fin 2 => basis (if a = 0 then i else j))) =
      -((metricRicciAt (I := I) (M := M) g x) (vec2 (basis i) (basis j)))
    rw [hleft]
    congr 1
    change ((metricRicciAt (I := I) (M := M) g x)
        (fun a : Fin 2 => basis (if a = 0 then i else j))) =
      ((metricRicciAt (I := I) (M := M) g x)
        (fun a : Fin 2 => if a = 0 then basis i else basis j))
    congr 1
    funext a
    by_cases h : a = 0 <;> simp [h]
  rw [hric] at hmain
  exact hmain

end Manifold


/-- The algebraic cancellation in the evolution of `|h|^2` in the
Anderson--Chow sign convention used throughout this file: the curvature
reaction is `+4 Q`. -/
theorem lichnerowicz_norm_cancellation (rough Q ricciPairing : ℝ) :
    2 * (rough + 2 * Q - 2 * ricciPairing) + 4 * ricciPairing =
      2 * rough + 4 * Q := by
  ring

/-- The pointwise algebraic content of the quotient evolution for
`q = |h|^2 / d^2`.  The hypotheses are the two evolution identities, the
product rule for the Laplacian of `u / d^2`, and the gradient identity for
`q`; the conclusion is the completed-square identity. -/
theorem quotient_evolution_identity
    (u d ut dt lapu lapd lapq graddq gradud graddd gradh2 Q ric2 : ℝ)
    (hd : d ≠ 0)
    (hu : ut - lapu = -2 * gradh2 + 4 * Q)
    (hd_ev : dt - lapd = 2 * ric2)
    (hlapq : lapq = lapu / d ^ 2 - 2 * u * lapd / d ^ 3 +
      6 * u * graddd / d ^ 4 - 4 * gradud / d ^ 3)
    (hgrad : graddq = gradud / d ^ 2 - 2 * u * graddd / d ^ 3) :
    ut / d ^ 2 - 2 * u * dt / d ^ 3 - lapq =
      2 / d * graddq -
        2 / d ^ 4 * (d ^ 2 * gradh2 - d * gradud + u * graddd) +
          4 / d ^ 3 * (d * Q - u * ric2) := by
  have hut : ut = lapu - 2 * gradh2 + 4 * Q := by linarith
  have hdt : dt = lapd + 2 * ric2 := by linarith
  rw [hut, hdt, hlapq, hgrad]
  field_simp [hd]
  ring

/-- The reaction term of the quotient evolution is bounded above by
`4 C rho q` once the Anderson--Chow inequality holds and the curvature
quadratic form is bounded above by `C d |h|^2`. -/
theorem quotient_reaction_bound
    (u d Q ric2 R rho C : ℝ)
    (hd : 0 < d) (hrho : 0 ≤ rho)
    (hdR : d = R + rho)
    (hAC : 0 ≤ u * ric2 - R * Q)
    (hQ : Q ≤ C * d * u) :
    4 / d ^ 3 * (d * Q - u * ric2) ≤ 4 * C * rho * (u / d ^ 2) := by
  field_simp [ne_of_gt hd]
  have hQrho : rho * Q ≤ rho * (C * d * u) :=
    mul_le_mul_of_nonneg_left hQ hrho
  have hident : d * Q - u * ric2 = -(u * ric2 - R * Q) + rho * Q := by
    rw [hdR]
    ring
  rw [hident]
  nlinarith [hAC, hQrho]




section LichnerowiczHeatSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
variable [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

/-- Raise the second index of a `(0,2)` tensor in a frame:
`h^{k}{}_{l} = g^{l a} h_{k a}`. -/
def raisedSecond (gInv h : Idx → Idx → ℝ) (k l : Idx) : ℝ :=
  ∑ a : Idx, gInv l a * h k a

/-- A frame-level solution of the Lichnerowicz heat equation along a Ricci flow.
The curvature is the curvature of `S` (`S.base.rm04`), the inverse metric is tied
to the metric of `S` by `inverseMetric`, and `roughLap` is the metric rough
Laplacian of `h` in the frame.  This is the component form of `∂_t h = Δ_L h`
with DGprod's `lichnerowiczLaplacian`. -/
structure IsLichnerowiczHeatSolution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real → InverseMetricComponents M Idx)
    (frame : Idx → (x : M) → TangentSpace I x)
    (h : Real → M → Idx → Idx → ℝ)
    (roughLap : Real → M → Idx → Idx → ℝ) : Prop where
  inverseMetric : ∀ (t : RealTimeInterval.RegularTime D) (x : M) (i j : Idx),
    (∑ b : Idx, gInv (t : Real) x i b *
      (S.base.metric (t : Real)).inner x (frame b x) (frame j x)) =
        if i = j then 1 else 0
  equation : ∀ (t : RealTimeInterval.RegularTime D) (x : M) (i j : Idx),
    HasDerivWithinAt (fun s : Real => h s x i j)
      (lichnerowiczLaplacian
        (fun i k j l => rm04Comp (S.base.rm04 (t : Real)) frame x i k j l)
        (gInv (t : Real) x)
        (fun a b => ricciCompInFrame S frame (t : Real) x a b)
        (h (t : Real) x)
        (raisedSecond (gInv (t : Real) x) (h (t : Real) x))
        (roughLap (t : Real) x) i j)
      D.carrier (t : Real)

/-- A faithful frame-level Lichnerowicz heat solution along `S`, now using
DGprod's actual metric rough Laplacian `roughLap0SField` of the tensor field
`H t` instead of an unconstrained component function. -/
structure IsLichnerowiczHeatSolutionField {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (H : Real → DifferentialGeometry.Tensor0SBundle.Tensor0SField
      (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2)
    (gInv : Real → InverseMetricComponents M Idx)
    (frame : Idx → (x : M) → TangentSpace I x) : Prop where
  inverseMetric : ∀ (t : RealTimeInterval.RegularTime D) (x : M) (i j : Idx),
    (∑ b : Idx, gInv (t : Real) x i b *
      (S.base.metric (t : Real)).inner x (frame b x) (frame j x)) =
        if i = j then 1 else 0
  symmetric : ∀ (t : RealTimeInterval.RegularTime D) (x : M) (i j : Idx),
    H (t : Real) x (vec2 (frame i x) (frame j x)) =
      H (t : Real) x (vec2 (frame j x) (frame i x))
  equation : ∀ (t : RealTimeInterval.RegularTime D) (x : M) (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => H s x (vec2 (frame i x) (frame j x)))
      (lichnerowiczLaplacian
        (fun i k j l => rm04Comp (S.base.rm04 (t : Real)) frame x i k j l)
        (gInv (t : Real) x)
        (fun a b => ricciCompInFrame S frame (t : Real) x a b)
        (fun a b => H (t : Real) x (vec2 (frame a x) (frame b x)))
        (fun a b => ∑ c : Idx, gInv (t : Real) x b c *
          H (t : Real) x (vec2 (frame a x) (frame c x)))
        (fun a b => (roughLap0SField (I := I) (M := M)
          (S.base.metric (t : Real)) (H (t : Real)) x)
            (vec2 (frame a x) (frame b x))) i j)
      D.carrier (t : Real)

end LichnerowiczHeatSolution


/-- `curvatureAction` is DGprod's `curvatureContraction` specialized to the
three-dimensional Riemann tensor reconstructed from `Ric`. -/
theorem curvatureAction_eq_curvatureContraction (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    curvatureAction Ric h i j =
      DifferentialGeometry.Geometry.Lichnerowicz.curvatureContraction
        (fun i k j l => rm3 Ric i k j l) h i j := rfl

/-- `rmQuadratic` is the quadratic form of DGprod's `curvatureContraction`. -/
theorem rmQuadratic_eq_curvatureContraction_quadratic
    (Ric h : Matrix (Fin 3) (Fin 3) ℝ) :
    rmQuadratic Ric h =
      ∑ i : Fin 3, ∑ j : Fin 3,
        DifferentialGeometry.Geometry.Lichnerowicz.curvatureContraction
          (fun i k j l => rm3 Ric i k j l) h i j * h i j := rfl





end DifferentialGeometry.RicciFlow.Linearized
