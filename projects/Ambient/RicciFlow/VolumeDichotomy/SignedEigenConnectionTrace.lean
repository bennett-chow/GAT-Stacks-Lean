import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionSynchronous
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionHodge
import RicciFlow.VolumeDichotomy.SignedPlaneTensorFields
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric

/-! # Synchronous connection corrections for the eigenvalue trace

A connection derivative commuted with a diagonal endomorphism has zero
principal diagonal entry. The geometric statements below concern the actual
projected connection and induced tensor jet, rather than a chosen matrix jet.

The projection convention is Chow et al., GSM206,
`tex/Chapter-5-Hypersurfaces.tex`, equations `Tang Proj` and
`Induced Cov Deriv Embedded Hyp`; here directions may be ambient and the
connection on the moving normal complement is used in each tensor slot.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

/-- This cancellation does not require skew symmetry of the connection matrix. -/
theorem diagonal_connection_commutator {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (μ : n → ℝ) (k : n) :
    (B * Matrix.diagonal μ - Matrix.diagonal μ * B) k k = 0 := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- The second covariant matrix jet at a synchronous point. The derivative
of the vanishing connection matrix can be nonzero, but its commutator with
the principal matrix contributes nothing to a principal diagonal entry. -/
theorem synchronous_second_matrix_jet_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (A₂ B₁ : Matrix n n ℝ) (μ : n → ℝ) (k : n) :
    (A₂ + (B₁ * Matrix.diagonal μ - Matrix.diagonal μ * B₁)) k k = A₂ k k := by
  simp only [Matrix.add_apply, diagonal_connection_commutator, add_zero]

/-- The differentiated matrix connection-slot correction vanishes on the
principal diagonal at a synchronous point. Local metric compatibility is
used to prove that the derivative of each diagonal connection coefficient is zero. -/
theorem synchronous_connection_correction_hasDerivAt_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    {A Γ : ℝ → Matrix n n ℝ} {A₁ Γ₁ : Matrix n n ℝ} {μ : n → ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A₁ i j) t)
    (hΓ : ∀ i j, HasDerivAt (fun s => Γ s i j) (Γ₁ i j) t)
    (hskew : ∀ᶠ s in nhds t, ∀ i j, Γ s i j = -Γ s j i)
    (hsync : Γ t = 0) (hdiag : A t = Matrix.diagonal μ) (k : n) :
    HasDerivAt (fun s => ((Γ s).transpose * A s + A s * Γ s) k k) 0 t := by
  have hz : (fun s => Γ s k k) =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [hskew] with s hs
    linarith [hs k k]
  have hd : Γ₁ k k = 0 :=
    ((hΓ k k).congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const t 0)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
    ((hΓ r k).mul (hA r k)).add ((hA k r).mul (hΓ r k)))
  have hdvalue : (∑ r, ((Γ₁ r k * A t r k + Γ t r k * A₁ r k) +
      (A₁ k r * Γ t r k + A t k r * Γ₁ r k))) = 0 := by
    simp [hsync, hdiag, Matrix.diagonal_apply, Finset.sum_add_distrib, hd,
      mul_ite, ite_mul]
  rw [hdvalue] at hh
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.mul_apply] using hh

private def hodgeConnectionArea (t i j : Fin 3) : ℝ :=
  let p := horizontalHodgePair t
  (if (i, j) = p then 1 else 0) - (if (j, i) = p then 1 else 0)

private def hodgeConnectionArray (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k l : Fin 3) : ℝ :=
  ∑ s, ∑ t, A s t * hodgeConnectionArea s i j * hodgeConnectionArea t l k

private theorem hodgeConnection_array_reconstruction
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hF : ∀ i j k l, R i j k l = -R j i k l)
    (hL : ∀ i j k l, R i j k l = -R i j l k) :
    R = hodgeConnectionArray (fun s t => R (horizontalHodgePair s).1
      (horizontalHodgePair s).2 (horizontalHodgePair t).2 (horizontalHodgePair t).1) := by
  let A := hodgeConnectionArray (fun s t => R (horizontalHodgePair s).1
    (horizontalHodgePair s).2 (horizontalHodgePair t).2 (horizontalHodgePair t).1)
  have ha (t i j : Fin 3) : hodgeConnectionArea t i j = -hodgeConnectionArea t j i := by
    unfold hodgeConnectionArea
    ring
  have hAF (i j k l : Fin 3) : A i j k l = -A j i k l := by
    dsimp only [A, hodgeConnectionArray]
    simp_rw [ha _ i j]
    simp [Finset.sum_neg_distrib]
  have hAL (i j k l : Fin 3) : A i j k l = -A i j l k := by
    dsimp only [A, hodgeConnectionArray]
    simp_rw [ha _ l k]
    simp [Finset.sum_neg_distrib]
  have hD (s t : Fin 3) :
      R (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).2 (horizontalHodgePair t).1 =
      A (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).2 (horizontalHodgePair t).1 := by
    fin_cases s <;> fin_cases t <;>
      norm_num [A, hodgeConnectionArray, hodgeConnectionArea, horizontalHodgePair,
        Fin.sum_univ_three]
  have hp (i j : Fin 3) : i = j ∨ ∃ t,
      (i = (horizontalHodgePair t).1 ∧ j = (horizontalHodgePair t).2) ∨
      (j = (horizontalHodgePair t).1 ∧ i = (horizontalHodgePair t).2) := by
    revert i j
    decide
  have hleft (s k l : Fin 3) : R (horizontalHodgePair s).1 (horizontalHodgePair s).2 k l =
      A (horizontalHodgePair s).1 (horizontalHodgePair s).2 k l := by
    rcases hp l k with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · linarith only [hL (horizontalHodgePair s).1 (horizontalHodgePair s).2 l l,
        hAL (horizontalHodgePair s).1 (horizontalHodgePair s).2 l l]
    · exact hD s t
    · linarith only [hD s t, hL (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).1 (horizontalHodgePair t).2,
        hAL (horizontalHodgePair s).1 (horizontalHodgePair s).2
        (horizontalHodgePair t).1 (horizontalHodgePair t).2]
  funext i j k l
  change R i j k l = A i j k l
  rcases hp i j with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · linarith only [hF i i k l, hAF i i k l]
  · exact hleft t k l
  · linarith only [hleft t k l, hF (horizontalHodgePair t).2 (horizontalHodgePair t).1 k l,
      hAF (horizontalHodgePair t).2 (horizontalHodgePair t).1 k l]

/-- Four curvature-slot connection corrections are exactly the two induced
exterior-square connection corrections. This identity holds before imposing
metric compatibility on the connection coefficients. -/
theorem hodge_four_slot_connection_correction
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (hF : ∀ i j k l, R i j k l = -R j i k l)
    (hL : ∀ i j k l, R i j k l = -R i j l k) (i j : Fin 3) :
    let (a, b) := horizontalHodgePair i
    let (c, d) := horizontalHodgePair j
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun s t => R (horizontalHodgePair s).1
      (horizontalHodgePair s).2 (horizontalHodgePair t).2 (horizontalHodgePair t).1
    (∑ r, (Γ r a * R r b d c + Γ r b * R a r d c +
      Γ r d * R a b r c + Γ r c * R a b d r)) =
      ((cyclicHodgeConnectionMatrix Γ).transpose * A +
        A * cyclicHodgeConnectionMatrix Γ) i j := by
  dsimp only
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun s t => R (horizontalHodgePair s).1
    (horizontalHodgePair s).2 (horizontalHodgePair t).2 (horizontalHodgePair t).1
  change (∑ r, (Γ r (horizontalHodgePair i).1 *
      R r (horizontalHodgePair i).2 (horizontalHodgePair j).2 (horizontalHodgePair j).1 +
    Γ r (horizontalHodgePair i).2 *
      R (horizontalHodgePair i).1 r (horizontalHodgePair j).2 (horizontalHodgePair j).1 +
    Γ r (horizontalHodgePair j).2 *
      R (horizontalHodgePair i).1 (horizontalHodgePair i).2 r (horizontalHodgePair j).1 +
    Γ r (horizontalHodgePair j).1 *
      R (horizontalHodgePair i).1 (horizontalHodgePair i).2 (horizontalHodgePair j).2 r)) =
    ((cyclicHodgeConnectionMatrix Γ).transpose * B + B * cyclicHodgeConnectionMatrix Γ) i j
  have hR : R = hodgeConnectionArray B := hodgeConnection_array_reconstruction R hF hL
  conv_lhs => rw [hR]
  fin_cases i <;> fin_cases j <;>
    norm_num [hodgeConnectionArray, hodgeConnectionArea, horizontalHodgePair,
      cyclicHodgeConnectionMatrix, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> ring

/-- Metric compatibility converts the actual four-slot correction into a
commutator. At a principal matrix its diagonal entry vanishes. -/
theorem hodge_four_slot_connection_correction_diagonal
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ)
    (hF : ∀ i j k l, R i j k l = -R j i k l)
    (hL : ∀ i j k l, R i j k l = -R i j l k)
    (hΓ : ∀ i j, Γ i j = -Γ j i)
    (hdiag : (fun s t => R (horizontalHodgePair s).1 (horizontalHodgePair s).2
      (horizontalHodgePair t).2 (horizontalHodgePair t).1) = Matrix.diagonal μ)
    (k : Fin 3) :
    let (a, b) := horizontalHodgePair k
    (∑ r, (Γ r a * R r b b a + Γ r b * R a r b a +
      Γ r b * R a b r a + Γ r a * R a b b r)) = 0 := by
  have hh := hodge_four_slot_connection_correction R Γ hF hL k k
  dsimp only at hh ⊢
  rw [cyclicHodgeConnectionMatrix_eq_of_skew Γ hΓ, hdiag] at hh
  rw [hh]
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hz : Γ k k = 0 := by linarith [hΓ k k]
  simp [hz]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- The projected derivative of a synchronous horizontal test vector is zero.
Only the unit-normal condition at the center is needed for this step. -/
theorem normalComplementCov_eq_zero_of_synchronous
    (g : SmoothRiemannianMetric I M)
    (ν U : SmoothTangentField (I := I) (M := M)) (x : M) (V : TangentSpace I x)
    (hunit : g.inner x (ν x) (ν x) = 1)
    (hsync : metricCov g (fun y => U y) x V =
      (-g.inner x (U x) (metricCov g (fun y => ν y) x V)) • ν x) :
    normalComplementCov g (fun y => ν y) (fun y => U y) x V = 0 := by
  unfold normalComplementCov normalComplementProjection
  rw [hsync]
  simp [hunit]

omit [T2Space M] in
/-- In synchronous horizontal slots the actual induced first derivative is
the scalar derivative of the moving tensor entry. This applies to every
curvature entry, including the off-diagonal entries in the eigenline gap sum. -/
theorem inducedTensorJet_eq_scalar_derivative_synchronous {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : g.inner x (ν x) (ν x) = 1)
    (hU : ∀ i, (fun y => g.inner y (U i y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hsync : ∀ i, metricCov g (fun y => U i y) x (X x) =
      (-g.inner x (U i x) (metricCov g (fun y => ν y) x (X x))) • ν x) :
    inducedTensorJet g (fun y => ν y) A x (X x) (fun i => U i x) =
      mvfderiv I (fun y => A y (fun i => U i y)) x (X x) := by
  rw [inducedTensorJet_eq_eval_derivative_sub_induced_slots g ν X A U x hU]
  have hz i := normalComplementCov_eq_zero_of_synchronous g ν (U i) x (X x)
    hunit (hsync i)
  simp only [hz]
  have hzero i : A x (Function.update (fun j => U j x) i 0) = 0 := by
    simpa only [zero_smul] using
      (A x).map_update_smul (fun j => U j x) i (0 : ℝ) (U i x)
  simp only [hzero, Finset.sum_const_zero, sub_zero]

omit [T2Space M] in
/-- Differentiating the moving-entry formula retains the derivative of the
actual projected connection slot correction. Its value vanishes in a synchronous
frame, but its derivative must still be accounted for in second-order traces. -/
theorem inducedTensorJet_derivative_eq_scalar_sub_connection_slots {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hU : ∀ i, (fun y => g.inner y (U i y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    mvfderiv I (fun y => inducedTensorJet g (fun z => ν z) A y (X y) (fun i => U i y))
        x (X x) =
      mvfderiv I (fun y => mvfderiv I (fun z => A z (fun i => U i z)) y (X y) -
        ∑ i, A y (Function.update (fun j => U j y) i
          (normalComplementCov g (fun z => ν z) (fun z => U i z) y (X y)))) x (X x) := by
  classical
  apply DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr
  have hlocal : ∀ᶠ y in nhds x, ∀ i,
      (fun z => g.inner z (U i z) (ν z)) =ᶠ[nhds y] fun _ => 0 :=
    Filter.eventually_all.mpr fun i => (hU i).eventuallyEq_nhds
  filter_upwards [hlocal] with y hy
  exact inducedTensorJet_eq_eval_derivative_sub_induced_slots g ν X A U y hy

omit [T2Space M] in
/-- The genuine covariant trace written in scalar moving entries with every
connection correction retained. In particular the first derivative of the
slot correction is inside the differentiated scalar function; synchrony of
its value alone does not permit deleting it. -/
theorem inducedTensorDriftLaplacian_eq_scalar_connection_trace {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hU : ∀ i, (fun y => g.inner y (U i y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    inducedTensorDriftLaplacian g f (fun y => ν y) A e U x =
      (∑ a, (mvfderiv I (fun y =>
          mvfderiv I (fun z => A z (fun i => U i z)) y (e a y) -
          ∑ i, A y (Function.update (fun j => U j y) i
            (normalComplementCov g (fun z => ν z) (fun z => U i z) y (e a y)))) x (e a x) -
        inducedTensorJet g (fun y => ν y) A x
          (metricCov g (fun y => e a y) x (e a x)) (fun i => U i x) -
        ∑ i, inducedTensorJet g (fun y => ν y) A x (e a x)
          (Function.update (fun j => U j x) i
            (normalComplementCov g (fun y => ν y) (fun y => U i y) x (e a x))))) -
      inducedTensorJet g (fun y => ν y) A x (gradFun g f x) (fun i => U i x) := by
  unfold inducedTensorDriftLaplacian
  simp_rw [inducedTensorJet_derivative_eq_scalar_sub_connection_slots g ν _ A U x hU]

omit [T2Space M] in
private theorem connectionTrace_jet_zero_slot {s : ℕ} (g : SmoothRiemannianMetric I M)
    (ν : ∀ y : M, TangentSpace I y) (A : Tensor0SField (I := I) (M := M) ∞ s)
    (x : M) (V : TangentSpace I x) (u : Fin s → TangentSpace I x) (i : Fin s)
    (hi : u i = 0) : inducedTensorJet g ν A x V u = 0 := by
  classical
  have hz {k : ℕ} (T : Tensor0SSpace k I x) (v : Fin k → TangentSpace I x)
      (j : Fin k) (hj : v j = 0) : T v = 0 := by
    have he : Function.update v j (0 : TangentSpace I x) = v :=
      Function.update_eq_self_iff.mpr hj.symm
    simpa only [zero_smul, he] using T.map_update_smul v j (0 : ℝ) (v j)
  unfold inducedTensorJet
  apply sub_eq_zero.mpr
  apply Eq.trans (hz (totalNabla0SFun s (metricCov g) A x) (Fin.cons V u) i.succ
    (by simpa only [Fin.cons_succ] using hi))
  symm
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst j; simp [hi]
  · apply mul_eq_zero_of_right
    exact hz (A x) _ i (by simpa only [Function.update_of_ne hij] using hi)

/-- A synchronous trace has only the differentiated connection-slot correction
left. All derivative-direction and drift corrections are scalar derivatives.
No orthonormality of the trace directions is required for this algebraic identity. -/
theorem inducedTensorDriftLaplacian_scalar_trace_synchronous [I.Boundaryless] {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : g.inner x (ν x) (ν x) = 1)
    (hU : ∀ i, (fun y => g.inner y (U i y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hsync : ∀ (V : TangentSpace I x) i, metricCov g (fun y => U i y) x V =
      (-g.inner x (U i x) (metricCov g (fun y => ν y) x V)) • ν x) :
    inducedTensorDriftLaplacian g f (fun y => ν y) A e U x =
      (∑ a, (mvfderiv I (fun y =>
          mvfderiv I (fun z => A z (fun i => U i z)) y (e a y) -
          ∑ i, A y (Function.update (fun j => U j y) i
            (normalComplementCov g (fun z => ν z) (fun z => U i z) y (e a y)))) x (e a x) -
        mvfderiv I (fun y => A y (fun i => U i y)) x
          (metricCov g (fun y => e a y) x (e a x)))) -
      mvfderiv I (fun y => A y (fun i => U i y)) x (gradFun g f x) := by
  classical
  rw [inducedTensorDriftLaplacian_eq_scalar_connection_trace g f ν A e U x hU]
  have hz a i := normalComplementCov_eq_zero_of_synchronous g ν (U i) x (e a x)
    hunit (hsync (e a x) i)
  have hj a i : inducedTensorJet g (fun y => ν y) A x (e a x)
      (Function.update (fun j => U j x) i 0) = 0 :=
    connectionTrace_jet_zero_slot g _ A x _ _ i (Function.update_self ..)
  simp only [hz, hj, Finset.sum_const_zero, sub_zero]
  have hv a := inducedTensorJet_eq_scalar_derivative_synchronous g ν
    (projectedEvolutionFieldDerivative g (e a) (e a)) A U x hunit hU
    (hsync (metricCov g (fun y => e a y) x (e a x)))
  let W : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f, gradFun_contMDiff_total g f.contMDiff⟩
  have hw := inducedTensorJet_eq_scalar_derivative_synchronous g ν W A U x hunit hU
    (hsync (gradFun g f x))
  change inducedTensorJet g (fun y => ν y) A x (gradFun g f x) (fun i => U i x) = _ at hw
  rw [hw]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hD : projectedEvolutionFieldDerivative g (e a) (e a) x =
      metricCov g (fun y => e a y) x (e a x) := rfl
  have hVa := hv a
  rw [hD] at hVa
  exact congrArg (fun z => _ - z) hVa

omit [T2Space M] in
/-- The actual projected derivative expands in the three horizontal frame
vectors with precisely the genuine induced connection coefficients. -/
theorem normalComplementCov_eq_sum_connectionMatrix
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (U : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (hON : HorizontalOrthonormalFrameAt g ν U x)
    (V : TangentSpace I x) (j : Fin 3) :
    normalComplementCov g (fun y => ν y) (fun y => U j y) x V =
      ∑ i, horizontalInducedConnectionMatrix g (fun y => ν y) U x V i j • U i x := by
  classical
  let v : Fin 4 → TangentSpace I x := Fin.cons (ν x) (fun i => U i x)
  have hv : ∀ a b, g.inner x (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a
    · refine Fin.cases ?_ (fun b => ?_) b
      · simpa [v] using hON.1
      · simpa [v, show (0 : Fin 4) ≠ b.succ from Ne.symm (Fin.succ_ne_zero b),
          g.symm x (ν x) (U b x)] using hON.2.1 b
    · refine Fin.cases ?_ (fun b => ?_) b
      · simpa [v] using hON.2.1 a
      · simpa [v] using hON.2.2 a b
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin,
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv.finrank_eq]
    exact hdim.symm
  let D := normalComplementCov g (fun y => ν y) (fun y => U j y) x V
  have hn : g.inner x (ν x) D = 0 := by
    rw [g.symm]
    exact normalComplementProjection_orthogonal g x (ν x) _ hON.1
  have he := Riemannian.expand_orthonormal g x hcard v hv D
  rw [Fin.sum_univ_succ] at he
  simp only [v, Fin.cons_zero, Fin.cons_succ, hn, zero_smul, zero_add] at he
  change D = _
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x (U i x) D]
  rfl

omit [T2Space M] in
/-- The genuine four curvature-slot connection corrections equal the Hodge
matrix connection correction in an orthonormal horizontal gauge. -/
theorem horizontalHodge_actual_connection_slots
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (U : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (hON : HorizontalOrthonormalFrameAt g ν U x)
    (hONgerm : ∀ i j, (fun y => g.inner y (U i y) (U j y)) =ᶠ[nhds x]
      fun _ => if i = j then 1 else 0)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (hF : ∀ i j k l, A x ![U i x, U j x, U k x, U l x] =
      -A x ![U j x, U i x, U k x, U l x])
    (hL : ∀ i j k l, A x ![U i x, U j x, U k x, U l x] =
      -A x ![U i x, U j x, U l x, U k x])
    (V : TangentSpace I x) (i j : Fin 3) :
    let slots : Fin 4 → Fin 3 := ![(horizontalHodgePair i).1, (horizontalHodgePair i).2,
      (horizontalHodgePair j).2, (horizontalHodgePair j).1]
    let B : Matrix (Fin 3) (Fin 3) ℝ := fun s t => A x
      ![U (horizontalHodgePair s).1 x, U (horizontalHodgePair s).2 x,
        U (horizontalHodgePair t).2 x, U (horizontalHodgePair t).1 x]
    let Γ := horizontalInducedConnectionMatrix g (fun y => ν y) U x V
    ∑ q, A x (Function.update (fun l => U (slots l) x) q
      (normalComplementCov g (fun y => ν y) (fun y => U (slots q) y) x V)) =
      (Γ.transpose * B + B * Γ) i j := by
  classical
  intro slots B Γ₀
  let R := fun a b c d : Fin 3 => A x ![U a x, U b x, U c x, U d x]
  let Γ := horizontalInducedConnectionMatrix g (fun y => ν y) U x V
  let u := fun j => U (slots j) x
  have hΓ : ∀ i j, Γ i j = -Γ j i :=
    horizontalInducedConnectionMatrix_skew g (fun y => ν y) U x V hON.2.1 hONgerm
  have hfinite := hodge_four_slot_connection_correction R Γ hF hL i j
  dsimp only at hfinite
  rw [cyclicHodgeConnectionMatrix_eq_of_skew Γ hΓ] at hfinite
  have hslot q : A x (Function.update u q
      (normalComplementCov g (fun y => ν y) (fun y => U (slots q) y) x V)) =
      ∑ r, Γ r (slots q) * A x (Function.update u q (U r x)) := by
    rw [normalComplementCov_eq_sum_connectionMatrix g ν U x hdim hON V (slots q)]
    calc _ = ∑ r, A x (Function.update u q (Γ r (slots q) • U r x)) :=
        (A x).toMultilinearMap.map_update_sum Finset.univ q
          (fun r => Γ r (slots q) • U r x) u
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [(A x).map_update_smul, smul_eq_mul]
  have hu0 r : Function.update u (0 : Fin 4) (U r x) =
      ![U r x, U (horizontalHodgePair i).2 x,
        U (horizontalHodgePair j).2 x, U (horizontalHodgePair j).1 x] := by
    ext l
    fin_cases l <;> simp [u, slots]
  have hu1 r : Function.update u (1 : Fin 4) (U r x) =
      ![U (horizontalHodgePair i).1 x, U r x,
        U (horizontalHodgePair j).2 x, U (horizontalHodgePair j).1 x] := by
    ext l
    fin_cases l <;> simp [u, slots]
  have hu2 r : Function.update u (2 : Fin 4) (U r x) =
      ![U (horizontalHodgePair i).1 x, U (horizontalHodgePair i).2 x,
        U r x, U (horizontalHodgePair j).1 x] := by
    ext l
    fin_cases l <;> simp [u, slots]
  have hu3 r : Function.update u (3 : Fin 4) (U r x) =
      ![U (horizontalHodgePair i).1 x, U (horizontalHodgePair i).2 x,
        U (horizontalHodgePair j).2 x, U r x] := by
    ext l
    fin_cases l <;> simp [u, slots]
  change (∑ q, A x (Function.update u q _)) = (Γ.transpose * B + B * Γ) i j
  simp_rw [hslot]
  rw [Finset.sum_comm]
  calc
    _ = ∑ r, (Γ r (horizontalHodgePair i).1 *
        R r (horizontalHodgePair i).2 (horizontalHodgePair j).2 (horizontalHodgePair j).1 +
      Γ r (horizontalHodgePair i).2 *
        R (horizontalHodgePair i).1 r (horizontalHodgePair j).2 (horizontalHodgePair j).1 +
      Γ r (horizontalHodgePair j).2 *
        R (horizontalHodgePair i).1 (horizontalHodgePair i).2 r (horizontalHodgePair j).1 +
      Γ r (horizontalHodgePair j).1 *
        R (horizontalHodgePair i).1 (horizontalHodgePair i).2 (horizontalHodgePair j).2 r) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
      rfl
    _ = (Γ.transpose * B + B * Γ) i j := hfinite

omit [T2Space M] in
/-- The connection matrix in the actual potential-adapted synchronous frame
vanishes in every ambient direction. -/
theorem potentialSynchronous_inducedConnectionMatrix_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (V : TangentSpace I x) :
    horizontalInducedConnectionMatrix g (fun y => G.normal y) G.horizontal x V = 0 := by
  ext i j
  have hz := normalComplementCov_eq_zero_of_synchronous g G.normal (G.horizontal j) x V
    (G.orthonormal_germ.self_of_nhds.1) (G.synchronous V j)
  simp [horizontalInducedConnectionMatrix, hz]

/-- A smooth field representing the actual projected connection derivative. -/
def eigenConnectionProjectedDerivativeField [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (ν X U : SmoothTangentField (I := I) (M := M)) :
    SmoothTangentField (I := I) (M := M) :=
  normalComplementSmoothField g ν (projectedEvolutionFieldDerivative g X U)

/-- Differentiating the genuine connection-slot correction along a smooth curve
contributes zero to a principal diagonal entry in the potential-adapted
synchronous frame. The derivative of the connection is retained and cancelled
by metric compatibility and the diagonal curvature matrix. -/
theorem horizontalHodge_connection_slots_curve_hasDerivAt_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M))
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    (b : Fin 3 → TangentSpace I (c t)) (G : PotentialSynchronousFrameAt g f (c t) b)
    (hdim : Module.finrank ℝ E = 4) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal (c t) = Matrix.diagonal μ)
    (k : Fin 3) :
    let slots : Fin 4 → Fin 3 := ![(horizontalHodgePair k).1, (horizontalHodgePair k).2,
      (horizontalHodgePair k).2, (horizontalHodgePair k).1]
    HasDerivAt (fun s => ∑ q, metricRm04 g (c s)
      (Function.update (fun j => G.horizontal (slots j) (c s)) q
        (normalComplementCov g (fun y => G.normal y)
          (fun y => G.horizontal (slots q) y) (c s) (X (c s))))) 0 t := by
  classical
  intro slots
  let A := fun s => horizontalHodgeSectionalMatrix g G.horizontal (c s)
  let Γ := fun s => horizontalInducedConnectionMatrix g (fun y => G.normal y)
    G.horizontal (c s) (X (c s))
  have hA i j : DifferentiableAt ℝ (fun s => A s i j) t := by
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
        G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1] (c t)
    exact (contMDiffAt_iff_contDiffAt.mp (hh.comp t hc)).differentiableAt (by simp)
  have hΓ i j : DifferentiableAt ℝ (fun s => Γ s i j) t := by
    let D := eigenConnectionProjectedDerivativeField g G.normal X (G.horizontal j)
    have hh := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g D (G.horizontal i)
    have hD y : D y = normalComplementCov g (fun z => G.normal z)
        (fun z => G.horizontal j z) y (X y) := rfl
    have he : (fun y => g.inner y (D y) (G.horizontal i y)) =
        (fun y => horizontalInducedConnectionMatrix g (fun z => G.normal z)
          G.horizontal y (X y) i j) := by
      funext y
      rw [hD]
      rfl
    rw [he] at hh
    exact (contMDiffAt_iff_contDiffAt.mp (hh.contMDiffAt.comp t hc)).differentiableAt (by simp)
  have hnear : ∀ᶠ s in nhds t,
      HorizontalOrthonormalFrameAt g G.normal G.horizontal (c s) ∧
      ∀ᶠ y in nhds (c s), HorizontalOrthonormalFrameAt g G.normal G.horizontal y :=
    hc.continuousAt.tendsto.eventually
      (G.orthonormal_germ.and G.orthonormal_germ.eventually_nhds)
  have hskew : ∀ᶠ s in nhds t, ∀ i j, Γ s i j = -Γ s j i := by
    filter_upwards [hnear] with s hs
    exact horizontalInducedConnectionMatrix_skew g (fun y => G.normal y)
      G.horizontal (c s) (X (c s)) hs.1.2.1
      (fun i j => hs.2.mono fun y hy => hy.2.2 i j)
  have hsync : Γ t = 0 :=
    potentialSynchronous_inducedConnectionMatrix_zero g f (c t) b G (X (c t))
  have hh := synchronous_connection_correction_hasDerivAt_zero
    (fun i j => (hA i j).hasDerivAt) (fun i j => (hΓ i j).hasDerivAt)
    hskew hsync hdiag k
  apply hh.congr_of_eventuallyEq
  filter_upwards [hnear] with s hs
  have hgeom := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g (c s))
  have hstd (i j k l : Fin 3) :
      tensor04StandardAt (metricRm04At g (c s)) (G.horizontal i (c s))
        (G.horizontal j (c s)) (G.horizontal k (c s)) (G.horizontal l (c s)) =
      metricRm04 g (c s) ![G.horizontal i (c s), G.horizontal j (c s),
        G.horizontal k (c s), G.horizontal l (c s)] := by
    rw [metricRm04_apply]
    rfl
  have hF i j k l := hgeom.anti_first (G.horizontal i (c s))
    (G.horizontal j (c s)) (G.horizontal k (c s)) (G.horizontal l (c s))
  have hL i j k l := hgeom.anti_last (G.horizontal i (c s))
    (G.horizontal j (c s)) (G.horizontal k (c s)) (G.horizontal l (c s))
  simp only [hstd] at hF hL
  exact horizontalHodge_actual_connection_slots g G.normal G.horizontal (c s) hdim hs.1
    (fun i j => hs.2.mono fun y hy => hy.2.2 i j) (metricRm04 g) hF hL (X (c s)) k k

/-- The scalar derivative of a genuine Hodge curvature matrix entry is the
induced curvature jet at the center of the constructed synchronous frame. -/
theorem horizontalHodgeSectionalMatrix_derivative_eq_inducedTensorJet
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (i j : Fin 3) :
    mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x (X x) =
      inducedTensorJet g (fun y => G.normal y) (metricRm04 g) x (X x)
        ![G.horizontal (horizontalHodgePair i).1 x, G.horizontal (horizontalHodgePair i).2 x,
          G.horizontal (horizontalHodgePair j).2 x, G.horizontal (horizontalHodgePair j).1 x] := by
  let U : Fin 4 → SmoothTangentField (I := I) (M := M) :=
    ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
      G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1]
  have hU k : (fun y => g.inner y (U k y) (G.normal y)) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [G.orthonormal_germ] with y hy
    fin_cases k <;> exact hy.2.1 _
  have hs k : metricCov g (fun y => U k y) x (X x) =
      (-g.inner x (U k x) (metricCov g (fun y => G.normal y) x (X x))) • G.normal x := by
    fin_cases k <;> exact G.synchronous (X x) _
  have hh := inducedTensorJet_eq_scalar_derivative_synchronous g G.normal X (metricRm04 g)
    U x G.orthonormal_germ.self_of_nhds.1 hU hs
  have hu y : (fun k => U k y) =
      ![G.horizontal (horizontalHodgePair i).1 y, G.horizontal (horizontalHodgePair i).2 y,
        G.horizontal (horizontalHodgePair j).2 y, G.horizontal (horizontalHodgePair j).1 y] := by
    ext k; fin_cases k <;> rfl
  simpa only [hu, horizontalHodgeSectionalMatrix] using hh.symm

end RicciFlow.VolumeDichotomy
