import RicciFlow.VolumeDichotomy.SignedAmbientReaction
import RicciFlow.VolumeDichotomy.SignedRadialDerivativeCodazzi
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Hamilton
import DifferentialGeometry.Geometry.Curvature.QuadraticContraction

/-! # The static curvature equation of a normalized gradient shrinker

The convention is `Rm(X,Y,Y,X) = sec(X,Y)` on orthonormal vectors.
GSM235, `tex/GRS-Chap-4.tex`, equations `eq: Laplace f of Riemann is`
and `eq:LaplacefOfRiemann`; MSM293, `tex/Chapter-01.tex`, equation
`eq:LaplacefOfRiemann`. The proof is entirely spatial and includes critical
points of the potential.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem vec4_eq (x : M) (A B C D : TangentSpace I x) :
    vec4 A B C D = ![A,B,C,D] := by ext i; fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem vec5_eq (x : M) (A B C D F : TangentSpace I x) :
    vec5 A B C D F = ![A,B,C,D,F] := by ext i; fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem cons_vec5_eq (x : M) (A B C D F G : TangentSpace I x) :
    Fin.cons A (vec5 B C D F G) = ![A,B,C,D,F,G] := by
  ext i; fin_cases i <;> rfl

omit [I.Boundaryless] in
private theorem iterCov_two (g : SmoothRiemannianMetric I M) (r : ℕ)
    (A : Tensor0SField (I := I) (M := M) ∞ r) :
    iterCov g r A 2 = covStep g (r+1) (covStep g r A) := by
  rfl

private theorem curvature_laplace_package
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    Rm04LapIn (identityInvMetric (Idx := Fin 4))
      (fun i j k l => metricRm04 g x ![b i,b j,b k,b l])
      (fun i j => ricciTensor g x (b i) (b j))
      (fun a c i j => iterCov g 2 (metricRicci g) 2 x ![b a,b c,b i,b j])
      (fun a c i j k l => iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b i,b j,b k,b l]) := by
  classical
  let K := metricCurvatureSections g
  have hinv := metricInverseInBasis_identity_of_orthonormal g b hON
  have hs := levi_civita_second_covariant_riemann_symmetries g (x := x)
  have hswap (a c i j k l : Fin 4) :
      iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b i,b j,b k,b l] =
        -iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b j,b i,b k,b l] := by
    simpa [cons_vec5_eq, iterCov_two, covStep, metricRm04, metricCov] using
      hs.2.1 (b a) (b c) (b j) (b i) (b k) (b l)
  have hpair (a c i j k l : Fin 4) :
      iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b i,b j,b k,b l] =
        iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b k,b l,b i,b j] := by
    simpa [cons_vec5_eq, iterCov_two, covStep, metricRm04, metricCov] using
      hs.2.2 (b a) (b c) (b i) (b j) (b k) (b l)
  have htrace (a c i j : Fin 4) :
      iterCov g 2 (metricRicci g) 2 x ![b a,b c,b i,b j] =
        ∑ p, ∑ q, identityInvMetric p q *
          iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b p,b i,b j,b q] := by
    simpa [vec4_eq, cons_vec5_eq, iterCov_two, covStep, metricRm04, metricRicci, metricCov] using
      levi_civita_second_covariant_ricci_eq_riemann_trace g b
        (identityInvMetric (Idx := Fin 4)) hinv (b a) (b c) (b i) (b j)
  refine ⟨?_, ?_, ?_, htrace, hswap, hpair, ?_⟩
  · intro p a c d i j
    simpa [cons_vec5_eq, iterCov_two, covStep, metricRm04, metricCov] using
      canRmSecond_nabla g (b p) (b a) (b c) (b d) (b i) (b j)
  · intro a c i j k l
    have hr0 := canRmRicci g (x := x) (b a) (b c) (![b i,b j,b k,b l])
    have hr : iterCov g 4 (metricRm04 g) 2 x (metricTraceInput (b a) (b c) ![b i,b j,b k,b l]) -
      iterCov g 4 (metricRm04 g) 2 x (metricTraceInput (b c) (b a) ![b i,b j,b k,b l]) =
      curvatureAction0SAt (metricRm13 g) (metricRm04 g x) (b a) (b c) ![b i,b j,b k,b l] := by
      simpa [iterCov_two, covStep, metricRm04, metricRm13, metricCov] using hr0
    rw [curvatureAction0SAt_eq_rm04 g b (identityInvMetric (Idx := Fin 4)) hinv
      (metricRm13 g) (metricRm04 g x)
      (rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g) (metricRm04 g)
        K.rm13Realizes K.rm04Realizes x)] at hr
    change iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b i,b j,b k,b l] -
      iterCov g 4 (metricRm04 g) 2 x ![b c,b a,b i,b j,b k,b l] = _ at hr
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hr ⊢
    refine hr.trans ?_
    congr 1
    rw [Fin.sum_univ_four]
    have hu (A B C D Z : TangentSpace I x) :
        Function.update ![A,B,C,D] (0 : Fin 4) Z = ![Z,B,C,D] ∧
        Function.update ![A,B,C,D] (1 : Fin 4) Z = ![A,Z,C,D] ∧
        Function.update ![A,B,C,D] (2 : Fin 4) Z = ![A,B,Z,D] ∧
        Function.update ![A,B,C,D] (3 : Fin 4) Z = ![A,B,C,Z] := by
      refine ⟨?_,?_,?_,?_⟩ <;> ext z <;> fin_cases z <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      (hu _ _ _ _ _).1, (hu _ _ _ _ _).2.1,
      (hu _ _ _ _ _).2.2.1, (hu _ _ _ _ _).2.2.2, vec4_eq]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  · intro i j
    have ht := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b
      (metricRicci g) (metricRm13 g) (metricRm04 g) K.ricciRealizes
      (rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g) (metricRm04 g)
        K.rm13Realizes K.rm04Realizes x) hON i j
    simpa only [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor, vec4_eq,
      identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using ht
  · intro a c i j
    rw [htrace, htrace]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [show identityInvMetric q p = identityInvMetric p q by
      simp [identityInvMetric, diagonalInvMetric, eq_comm]]
    congr 1
    have h₁ := hpair a c q i j p
    have h₂ := hswap a c j p q i
    have h₃ := hs.1 (b a) (b c) (b p) (b j) (b q) (b i)
    have h₄ := hpair a c p j i q
    have h₃' : iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b p,b j,b q,b i] =
        -iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b p,b j,b i,b q] := by
      simpa [cons_vec5_eq, iterCov_two, covStep, metricRm04, metricCov] using h₃
    linarith

variable [SigmaCompactSpace M]

private theorem soliton_cov_gradient_in_basis
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (V : TangentSpace I x) :
    (LeviCivita g).toFun (gradFun g f) x V =
      (1/2 : ℝ) • V - ∑ p, ricciTensor g x V (b p) • b p := by
  classical
  have hinv := metricInverseInBasis_identity_of_orthonormal g b hON
  apply b.repr.injective
  ext j
  have hc (W : TangentSpace I x) : b.repr W j = g.inner x W (b j) := by
    have he := basis_repr_eq_sum_inv_inner g x b (identityInvMetric (Idx := Fin 4)) hinv W j
    simpa [identityInvMetric, diagonalInvMetric] using he
  rw [hc, hc]
  have he := hn.2.1 x V (b j)
  rw [hessFun_eq_cov_grad g f.contMDiff] at he
  have he' : g.inner x ((LeviCivita g).toFun (gradFun g f) x V) (b j) =
      (1/2:ℝ) * g.inner x V (b j) - ricciTensor g x V (b j) := by
    linarith
  simpa [hON] using he'

private theorem tensor_slot_cov_gradient
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 4 I x) (u : Fin 4 → TangentSpace I x) (k : Fin 4)
    (V : TangentSpace I x) :
    A (Function.update u k ((LeviCivita g).toFun (gradFun g f) x V)) =
      (1/2 : ℝ) * A (Function.update u k V) -
        ∑ p, ricciTensor g x V (b p) * A (Function.update u k (b p)) := by
  rw [soliton_cov_gradient_in_basis hn x b hON]
  change A.toMultilinearMap (Function.update u k ((1/2:ℝ) • V -
    ∑ p, ricciTensor g x V (b p) • b p)) =
    (1/2:ℝ) * A.toMultilinearMap (Function.update u k V) -
      ∑ p, ricciTensor g x V (b p) * A.toMultilinearMap (Function.update u k (b p))
  rw [A.toMultilinearMap.map_update_sub, A.toMultilinearMap.map_update_smul,
    A.toMultilinearMap.map_update_sum]
  simp only [A.toMultilinearMap.map_update_smul, smul_eq_mul]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem weighted_rough_rm_trace
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (i j k l : Fin 4) :
    weightedRoughLaplacian0S g f (metricRm04 g) x ![b i,b j,b k,b l] =
      (∑ p, iterCov g 4 (metricRm04 g) 2 x ![b p,b p,b i,b j,b k,b l]) -
        iterCov g 4 (metricRm04 g) 1 x ![gradFun g f x,b i,b j,b k,b l] := by
  classical
  have hinv := metricInverseInBasis_identity_of_orthonormal g b hON
  rw [weightedRoughLaplacian0S]
  rw [Tensor0SSpace.sub_apply, roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b (identityInvMetric (Idx := Fin 4)) hinv]
  unfold metricTrace0S2InBasis
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [tensor0S_curry_apply_cons]
  rfl

private theorem rm_quad_reaction
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hR : Rm04Symm R)
    (i j k l : Fin 4) :
    rmQuad (identityInvMetric (Idx := Fin 4)) R i j k l =
      solitonCurvatureReaction R i j k l := by
  have hb (a c d e : Fin 4) :
      bComp (identityInvMetric (Idx := Fin 4)) R a c d e =
        -solitonCurvatureB R a c d e := by
    unfold bComp solitonCurvatureB
    rw [neg_neg]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single p]
    · simp [identityInvMetric, diagonalInvMetric]
    · intro q _ hqp
      simp [identityInvMetric, diagonalInvMetric, Ne.symm hqp]
    · simp
  rw [rmQuad_eq_b _ hR (fun a c => by simp [identityInvMetric, diagonalInvMetric, eq_comm])]
  simp only [hb, solitonCurvatureReaction]
  ring

private theorem normalized_soliton_curvature_component
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (i j k l : Fin 4) :
    -(weightedRoughLaplacian0S g f (metricRm04 g) x ![b i,b j,b k,b l]) =
      solitonCurvatureReaction (fun a c d e => metricRm04 g x ![b a,b c,b d,b e])
        i j k l - metricRm04 g x ![b i,b j,b k,b l] := by
  classical
  let R := fun a c d e => metricRm04 g x ![b a,b c,b d,b e]
  let Ric := fun a c => ricciTensor g x (b a) (b c)
  let N2 := fun a c d e => iterCov g 2 (metricRicci g) 2 x ![b a,b c,b d,b e]
  let R2 := fun a c d e p q => iterCov g 4 (metricRm04 g) 2 x ![b a,b c,b d,b e,b p,b q]
  let T := fun A B C D F => iterCov g 4 (metricRm04 g) 1 x ![A,B,C,D,F]
  let G := gradFun g f x
  let D := fun V => (LeviCivita g).toFun (gradFun g f) x V
  have hA := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hstd (A B C D : TangentSpace I x) :
      tensor04StandardAt (metricRm04At g x) A B C D = metricRm04 g x ![A,B,C,D] := by
    rw [metricRm04_apply]; rfl
  have hF (A B C D : TangentSpace I x) :
      metricRm04 g x ![A,B,C,D] = -metricRm04 g x ![B,A,C,D] := by
    simpa only [hstd] using hA.anti_first A B C D
  have hL (A B C D : TangentSpace I x) :
      metricRm04 g x ![A,B,C,D] = -metricRm04 g x ![A,B,D,C] := by
    simpa only [hstd] using hA.anti_last A B C D
  have hP (A B C D : TangentSpace I x) :
      metricRm04 g x ![A,B,C,D] = metricRm04 g x ![C,D,A,B] := by
    simpa only [hstd] using hA.pair_swap A B C D
  have hR : Rm04Symm R := by
    refine ⟨fun a c d e => hF _ _ _ _, fun a c d e => hL _ _ _ _,
      fun a c d e => hP _ _ _ _, ?_⟩
    intro a c d e
    simpa only [hstd] using hA.bianchi (b a) (b c) (b d) (b e)
  have hpack : Rm04LapIn (identityInvMetric (Idx := Fin 4)) R Ric N2 R2 :=
    curvature_laplace_package g x b hON
  have hlap := rmHess_eq_lap (identityInvMetric (Idx := Fin 4)) hR
    (fun a c => by simp [identityInvMetric, diagonalInvMetric, eq_comm]) hpack
    (Rup := Ric) (fun a c => by simp [identityInvMetric, diagonalInvMetric]) i j k l
  have hs := levi_civita_covariant_riemann_symmetries g (x := x)
  have htP (A B C D F : TangentSpace I x) : T A B C D F = T A D F B C := by
    simpa [T, vec5_eq, iterCov, covStep, metricRm04, metricCov] using hs.2.2 A B C D F
  have htF (A B C D F : TangentSpace I x) : T A B C D F = -T A C B D F := by
    simpa [T, vec5_eq, iterCov, covStep, metricRm04, metricCov] using hs.2.1 A C B D F
  have hbi0 := levi_civita_second_bianchi g (x := x) G (b i) (b j) (b k) (b l)
  have hbi : T G (b i) (b j) (b k) (b l) + T (b i) (b j) G (b k) (b l) +
    T (b j) G (b i) (b k) (b l) = 0 := by
    simpa [T, vec5_eq, iterCov, covStep, metricRm04, metricCov] using hbi0
  have hcI := soliton_rm_derivative_gradient_eq hn.2.1 x (b i) (b k) (b l) (b j)
  have hcJ := soliton_rm_derivative_gradient_eq hn.2.1 x (b j) (b k) (b l) (b i)
  change T (b i) (b k) (b l) (b j) G =
    N2 i k l j - N2 i l k j - metricRm04 g x ![b k,b l,b j,D (b i)] at hcI
  change T (b j) (b k) (b l) (b i) G =
    N2 j k l i - N2 j l k i - metricRm04 g x ![b k,b l,b i,D (b j)] at hcJ
  rw [hpack.n2RicSym i k l j, hpack.n2RicSym i l k j] at hcI
  rw [hpack.n2RicSym j k l i, hpack.n2RicSym j l k i] at hcJ
  rw [htP, hP, hF (b j)] at hcI
  rw [htP, hP] at hcJ
  rw [htF (b j) G (b i)] at hbi
  have hhess : rmHess N2 i j k l = T G (b i) (b j) (b k) (b l) +
      metricRm04 g x ![D (b i),b j,b k,b l] +
      metricRm04 g x ![b i,D (b j),b k,b l] := by
    dsimp only [rmHess]
    linarith
  have hu0 (A B C F Z : TangentSpace I x) :
      Function.update ![A,B,C,F] (0 : Fin 4) Z = ![Z,B,C,F] := by
    ext z; fin_cases z <;> simp
  have hu1 (A B C F Z : TangentSpace I x) :
      Function.update ![A,B,C,F] (1 : Fin 4) Z = ![A,Z,C,F] := by
    ext z; fin_cases z <;> simp
  have hI := tensor_slot_cov_gradient hn x b hON (metricRm04 g x)
    ![b i,b j,b k,b l] 0 (b i)
  have hJ := tensor_slot_cov_gradient hn x b hON (metricRm04 g x)
    ![b i,b j,b k,b l] 1 (b j)
  simp only [hu0] at hI
  simp only [hu1] at hJ
  change metricRm04 g x ![D (b i),b j,b k,b l] =
    (1/2:ℝ) * R i j k l - ∑ p, Ric i p * R p j k l at hI
  change metricRm04 g x ![b i,D (b j),b k,b l] =
    (1/2:ℝ) * R i j k l - ∑ p, Ric j p * R i p k l at hJ
  rw [hI,hJ] at hhess
  rw [rm_quad_reaction R hR] at hlap
  have ht := weighted_rough_rm_trace g f x b hON i j k l
  change weightedRoughLaplacian0S g f (metricRm04 g) x ![b i,b j,b k,b l] =
    (∑ p, R2 p p i j k l) - T G (b i) (b j) (b k) (b l) at ht
  simp only [rmLap, identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hlap
  change -_ = solitonCurvatureReaction R i j k l - R i j k l
  linarith

/-- Every normalized gradient Ricci shrinker satisfies the full static ambient
curvature equation in every orthonormal four-basis, including critical points. -/
theorem ambientSolitonCurvatureEquation_of_normalizedGradientRicciSoliton
    {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) : AmbientSolitonCurvatureEquation g f := by
  intro x b hON
  dsimp only
  intro i j k l
  exact normalized_soliton_curvature_component hn x b hON i j k l

end RicciFlow.VolumeDichotomy
