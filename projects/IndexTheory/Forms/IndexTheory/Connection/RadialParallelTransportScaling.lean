import IndexTheory.Connection.AlongCurveReparameterization
import IndexTheory.Connection.JointRadialAlternatingTransport

/-! # Radial reparameterization of parallel transport -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem parallel_section_eq_rescale
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ η : ℝ → M} {Z : ∀ t, V (γ t)} {W : ∀ t, V (η t)}
    {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
    (hpath : γ = fun t => η (τ*t))
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc (0:ℝ) 1))
    (hZ : MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun t => (⟨γ t,Z t⟩ : TotalSpace F V)) (Icc (0:ℝ) 1))
    (hW : MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun t => (⟨η t,W t⟩ : TotalSpace F V)) (Icc (0:ℝ) 1))
    (hZpar : ∀ t ∈ Icc (0:ℝ) 1, cov.derivAlongWithin γ Z (Icc (0:ℝ) 1) t = 0)
    (hWpar : ∀ t ∈ Icc (0:ℝ) 1, cov.derivAlongWithin η W (Icc (0:ℝ) 1) t = 0)
    (hinit : HEq (Z 0) (W (τ*0))) : ∀ t ∈ Icc (0:ℝ) 1, HEq (Z t) (W (τ*t)) := by
  subst γ
  have hmaps : MapsTo (fun t : ℝ => τ*t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := by
    intro t ht
    exact ⟨mul_nonneg hτ.1 ht.1, (mul_le_mul_of_nonneg_left ht.2 hτ.1).trans (by simpa using hτ.2)⟩
  have hb (t : ℝ) : HasDerivWithinAt (fun s : ℝ => τ*s) τ (Icc (0:ℝ) 1) t := by
    simpa using ((hasDerivAt_id t).const_mul τ).hasDerivWithinAt
  have hcomp : MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun t => (⟨η (τ*t),W (τ*t)⟩ : TotalSpace F V)) (Icc (0:ℝ) 1) := by
    intro t ht
    exact (hW (τ*t) (hmaps ht)).comp t
      (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hb t).differentiableWithinAt) hmaps
  have hpar (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      cov.derivAlongWithin (fun s => η (τ*s)) (fun s => W (τ*s)) (Icc (0:ℝ) 1) t = 0 := by
    have hh := cov.derivAlongWithin_comp (hW (τ*t) (hmaps ht)) (hb t) hmaps
      (uniqueDiffOn_Icc zero_lt_one t ht)
    exact hh.trans (by rw [hWpar (τ*t) (hmaps ht), smul_zero])
  have hi : Z 0 = W (τ*0) := eq_of_heq hinit
  intro t ht
  exact heq_of_eq (cov.parallel_section_eq_on_Icc hcov
    (left_mem_Icc.mpr zero_le_one) hγ hZ hcomp hZpar hpar hi t ht)
end Generic

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private instance scalingTangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance scalingTangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance scalingTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private abbrev scalingAlternatingConnection (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  (LeviCivita g).alternating k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem scalingAlternatingConnection_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (scalingAlternatingConnection g k) ∞ :=
  inferInstance

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Parallel transport on a radial subpath is the original transport with rescaled time. -/
theorem radial_alternating_transport_rescale
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ]
    (k : ℕ) (D : Set (M × M))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [f.IsLinear ℝ]
    (Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ))
    (hrad : ∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
      (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) ∈ D ∧
      (e (B.inv (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))))).2 = t • (e (B.inv z.val)).2)
    (h0 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a)
    (hmd : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),Q t z a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1))
    (hpar : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (scalingAlternatingConnection g k).derivAlongWithin
        (fun s => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (s • (e (B.inv z.val)).2)))
        (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0)
    (z : D) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ u ∈ Icc (0:ℝ) 1,
      Q u ⟨(z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (τ • (e (B.inv z.val)).2))), (hrad z τ hτ).1⟩ a =
      Q (τ*u) z a := by
  let δ (t : ℝ) (x : D) := expMapIntrinsic g hEnorm x.val.1
    (e.symmL ℝ x.val.1 (t • (e (B.inv x.val)).2))
  let zτ : D := ⟨(z.val.1,δ τ z),(hrad z τ hτ).1⟩
  have hcoord : (e (B.inv zτ.val)).2 = τ • (e (B.inv z.val)).2 := (hrad z τ hτ).2
  have hpath : (fun u => δ u zτ) = fun u => δ (τ*u) z := by
    funext u
    dsimp only [δ]
    change expMapIntrinsic g hEnorm z.val.1
      (e.symmL ℝ z.val.1 (u • (e (B.inv zτ.val)).2)) = _
    rw [hcoord, smul_smul, mul_comm u τ]
  have hγ : ContMDiffOn 𝓘(ℝ,ℝ) I 1 (fun u => δ u zτ) (Icc (0:ℝ) 1) := by
    have hv : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞
        (fun u : ℝ => u • (show E from e.symmL ℝ zτ.val.1 (e (B.inv zτ.val)).2)) :=
      contMDiff_id.smul contMDiff_const
    have hs := (intrinsicFiber_smooth g hEnorm zτ.val.1).comp hv
    have heq : (fun u => δ u zτ) = fun u : ℝ =>
        expMapIntrinsic g hEnorm zτ.val.1
          (show TangentSpace I zτ.val.1 from u •
            (show E from e.symmL ℝ zτ.val.1 (e (B.inv zτ.val)).2)) := by
      funext u
      dsimp only [δ]
      rw [map_smul]
      rfl
    rw [heq]
    exact hs.contMDiffOn.of_le (by simp)
  have hh := parallel_section_eq_rescale (scalingAlternatingConnection g k)
    (scalingAlternatingConnection_smooth g k) hτ hpath hγ (hmd zτ a) (hmd z a)
    (hpar zτ a) (hpar z a) (by
      apply heq_of_eq
      have hz : Q (τ*0) z a = Q 0 z a := by
        exact congrArg (fun u : ℝ => (show E [⋀^Fin k]→L[ℝ] ℝ from Q u z a)) (mul_zero τ)
      exact (h0 zτ a).trans ((h0 z a).symm.trans hz.symm))
  intro u hu
  exact eq_of_heq (hh u hu)

/-- The endpoint radial frame agrees with its pathwise transport and is parallel along each radial path. -/
theorem radial_alternating_frame_parallel
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ]
    (k : ℕ) (D : Set (M × M))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [f.IsLinear ℝ]
    (Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ))
    (hrad : ∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
      (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) ∈ D ∧
      (e (B.inv (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))))).2 = t • (e (B.inv z.val)).2)
    (h0 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a)
    (hmd : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),Q t z a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1))
    (hpar : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (scalingAlternatingConnection g k).derivAlongWithin
        (fun s => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (s • (e (B.inv z.val)).2)))
        (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (h1 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a)
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    (∀ τ ∈ Icc (0:ℝ) 1,
      T z.val.1 (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (τ • (e (B.inv z.val)).2))) a = Q τ z a) ∧
    ∀ τ ∈ Icc (0:ℝ) 1,
      (scalingAlternatingConnection g k).derivAlongWithin
        (fun u => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (u • (e (B.inv z.val)).2)))
        (fun u => T z.val.1 (expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (u • (e (B.inv z.val)).2))) a) (Icc (0:ℝ) 1) τ = 0 := by
  let δ (u : ℝ) := expMapIntrinsic g hEnorm z.val.1
    (e.symmL ℝ z.val.1 (u • (e (B.inv z.val)).2))
  have heq (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : T z.val.1 (δ τ) a = Q τ z a := by
    let zτ : D := ⟨(z.val.1,δ τ),(hrad z τ hτ).1⟩
    have hr := radial_alternating_transport_rescale g hEnorm c B e k D f Q hrad h0 hmd hpar
      z hτ a 1 (right_mem_Icc.mpr zero_le_one)
    have hz : Q (τ*1) z a = Q τ z a :=
      congrArg (fun u : ℝ => (show E [⋀^Fin k]→L[ℝ] ℝ from Q u z a)) (mul_one τ)
    exact (h1 zτ a).symm.trans (hr.trans hz)
  refine ⟨heq, fun τ hτ => ?_⟩
  exact ((scalingAlternatingConnection g k).derivAlongWithin_congr heq (heq τ hτ)).trans
    (hpar z a τ hτ)

end DifferentialGeometry.Geometry.Riemannian.Variation
end
