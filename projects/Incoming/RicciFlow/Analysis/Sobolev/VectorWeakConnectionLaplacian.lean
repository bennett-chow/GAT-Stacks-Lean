/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The native weak vector connection Laplacian

The operator is defined by testing its covariant energy against every native H¹
vector. Its graph is closed, with strong H¹ recovery from both L² graph limits.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual all-H¹ variational relation in true vector L². -/
def VectorWeakConnectionRelation (g : SmoothRiemannianMetric I M)
    (u f : TensorL2 1 0 g) : Prop :=
  ∃ a : TensorH1Compl g 1 0, TensorH1ComplToTensorL2 g 1 0 a = u ∧
    ∀ b : TensorH1Compl g 1 0,
      ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ =
        ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ

private def weakGraph (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (TensorL2 1 0 g × TensorL2 1 0 g) where
  carrier := {z | VectorWeakConnectionRelation g z.1 z.2}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hea⟩ ⟨b,hb,heb⟩
    refine ⟨a+b,?_,?_⟩
    · simp only [map_add,ha,hb,Prod.fst_add]
    · intro c
      simp only [map_add,inner_add_left,hea,heb,Prod.snd_add]
  smul_mem' := by
    rintro r x ⟨a,ha,hea⟩
    refine ⟨r • a,?_,?_⟩
    · simp only [map_smul,ha,Prod.smul_fst]
    · intro c
      simp only [map_smul,real_inner_smul_left,hea,Prod.smul_snd]

private lemma weakGraph_single (g : SmoothRiemannianMetric I M)
    (x : TensorL2 1 0 g × TensorL2 1 0 g) (hx : x ∈ weakGraph g) (hz : x.1 = 0) :
    x.2 = 0 := by
  obtain ⟨a,ha,he⟩ := hx
  have ha0 : a = 0 := vectorH1ToTensorL2_injective g (by simpa only [map_zero] using ha.trans hz)
  apply (denseRange_vectorH1ToTensorL2 g).eq_zero_of_inner_left ℝ
  intro b
  simpa only [ha0,map_zero,inner_zero_left] using (he b).symm

/-- The actual weak connection Laplacian, with the variationally produced domain. -/
def vectorWeakConnectionLaplacian (g : SmoothRiemannianMetric I M) :
    TensorL2 1 0 g →ₗ.[ℝ] TensorL2 1 0 g := (weakGraph g).toLinearPMap

/-- Its graph is exactly the all-native-H¹ relation. -/
theorem vectorWeakConnectionLaplacian_graph (g : SmoothRiemannianMetric I M)
    (u f : TensorL2 1 0 g) :
    (u,f) ∈ (vectorWeakConnectionLaplacian g).graph ↔
      VectorWeakConnectionRelation g u f := by
  change (u,f) ∈ (weakGraph g).toLinearPMap.graph ↔ _
  rw [Submodule.toLinearPMap_graph_eq _ (weakGraph_single g)]
  rfl

/-- The domain is precisely the first projection of the actual weak relation. -/
theorem vectorWeakConnectionLaplacian_domain (g : SmoothRiemannianMetric I M)
    (u : TensorL2 1 0 g) :
    u ∈ (vectorWeakConnectionLaplacian g).domain ↔
      ∃ f : TensorL2 1 0 g, VectorWeakConnectionRelation g u f := by
  simp only [LinearPMap.mem_domain_iff,vectorWeakConnectionLaplacian_graph]

/-- Every operator-domain vector has one native lift and the exact energy and graph norms. -/
theorem vectorWeakConnectionLaplacian_unique_lift (g : SmoothRiemannianMetric I M)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    ∃! a : TensorH1Compl g 1 0,
      TensorH1ComplToTensorL2 g 1 0 a = (z : TensorL2 1 0 g) ∧
      (∀ b : TensorH1Compl g 1 0,
        ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ =
          ⟪vectorWeakConnectionLaplacian g z,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) ∧
      ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2 =
        ⟪vectorWeakConnectionLaplacian g z,(z : TensorL2 1 0 g)⟫_ℝ ∧
      ‖a‖ ^ 2 = ‖(z : TensorL2 1 0 g)‖ ^ 2 +
        ⟪vectorWeakConnectionLaplacian g z,(z : TensorL2 1 0 g)⟫_ℝ := by
  obtain ⟨a,ha,he⟩ := (vectorWeakConnectionLaplacian_graph g _ _).mp
    ((vectorWeakConnectionLaplacian g).mem_graph z)
  have hen := he a
  rw [real_inner_self_eq_norm_sq,ha] at hen
  refine ⟨a,⟨ha,he,hen,?_⟩,?_⟩
  · rw [vectorH1_norm_sq_eq_mass_add_covGrad,ha,hen]
  · intro b hb
    exact vectorH1ToTensorL2_injective g (hb.1.trans ha.symm)

/-- The compact output is minus the rough Laplacian, including its zero-model branch. -/
def vectorWeakConnectionCoreOutput (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 1 0) : SmoothCcTensor g 1 0 := vectorH1GreenTest g T - T

private lemma inner_split (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 1 0) :
    ⟪a,b⟫_ℝ = ⟪TensorH1ComplToTensorL2 g 1 0 a,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
      ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ := by
  have h := vectorH1_norm_sq_eq_mass_add_covGrad g (a+b)
  simp only [map_add,norm_add_sq_real] at h
  linarith [vectorH1_norm_sq_eq_mass_add_covGrad g a,
    vectorH1_norm_sq_eq_mass_add_covGrad g b]

/-- Every literal compact tensor lies in the operator domain, with its actual signed output. -/
theorem vectorWeakConnectionLaplacian_core (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 1 0) :
    ∃ h : (T : TensorL2 1 0 g) ∈ (vectorWeakConnectionLaplacian g).domain,
      vectorWeakConnectionLaplacian g ⟨(T : TensorL2 1 0 g),h⟩ =
        (vectorWeakConnectionCoreOutput g T : TensorL2 1 0 g) := by
  have hg : ((T : TensorL2 1 0 g),
      (vectorWeakConnectionCoreOutput g T : TensorL2 1 0 g)) ∈
      (vectorWeakConnectionLaplacian g).graph := by
    apply (vectorWeakConnectionLaplacian_graph g _ _).mpr
    refine ⟨smoothToTensorH1Compl g 1 0 ⟨T⟩,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0 _,?_⟩
    intro b
    have h := vectorH1_inner_greenTest g T b
    rw [inner_split,TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe] at h
    change _ = ⟪((vectorH1GreenTest g T - T : SmoothCcTensor g 1 0) : TensorL2 1 0 g),_⟫_ℝ
    rw [UniformSpace.Completion.coe_sub,inner_sub_left]
    linarith
  exact ⟨LinearPMap.mem_domain_of_mem_graph hg,
    (LinearPMap.image_iff _).mpr hg |>.symm⟩

/-- The actual weak connection Laplacian is densely defined. -/
theorem dense_vectorWeakConnectionLaplacian_domain (g : SmoothRiemannianMetric I M) :
    Dense ((vectorWeakConnectionLaplacian g).domain : Set (TensorL2 1 0 g)) := by
  apply (denseRange_compactTangentTensorL2 g).mono
  rintro _ ⟨U,rfl⟩
  exact (vectorWeakConnectionLaplacian_core g (compactTangentTensorEquiv g U)).choose

/-- Symmetry holds on the actual variational domain. -/
theorem vectorWeakConnectionLaplacian_symmetric (g : SmoothRiemannianMetric I M)
    (u v : (vectorWeakConnectionLaplacian g).domain) :
    ⟪vectorWeakConnectionLaplacian g u,(v : TensorL2 1 0 g)⟫_ℝ =
      ⟪(u : TensorL2 1 0 g),vectorWeakConnectionLaplacian g v⟫_ℝ := by
  obtain ⟨a,ha,_⟩ := vectorWeakConnectionLaplacian_unique_lift g u
  obtain ⟨b,hb,_⟩ := vectorWeakConnectionLaplacian_unique_lift g v
  rw [← ha.1,← hb.1,← ha.2.1 b]
  exact (real_inner_comm _ _).trans ((hb.2.1 a).trans (real_inner_comm _ _))

/-- Positivity has the same sign as the actual covariant energy. -/
theorem vectorWeakConnectionLaplacian_nonneg (g : SmoothRiemannianMetric I M)
    (u : (vectorWeakConnectionLaplacian g).domain) :
    0 ≤ ⟪vectorWeakConnectionLaplacian g u,(u : TensorL2 1 0 g)⟫_ℝ := by
  obtain ⟨a,ha,_⟩ := vectorWeakConnectionLaplacian_unique_lift g u
  rw [← ha.2.2.1]
  positivity

private lemma weak_norm_bound (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 1 0) (f : TensorL2 1 0 g)
    (h : ∀ b : TensorH1Compl g 1 0,
      ⟪tensorCovGradL2Compl g 1 0 a,tensorCovGradL2Compl g 1 0 b⟫_ℝ =
        ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) :
    ‖a‖ ≤ ‖TensorH1ComplToTensorL2 g 1 0 a‖ + ‖f‖ := by
  have he := h a
  rw [real_inner_self_eq_norm_sq] at he
  have hn := vectorH1_norm_sq_eq_mass_add_covGrad g a
  have hc := real_inner_le_norm f (TensorH1ComplToTensorL2 g 1 0 a)
  have hf := norm_nonneg f
  have hj := norm_nonneg (TensorH1ComplToTensorL2 g 1 0 a)
  nlinarith [norm_nonneg a,mul_nonneg hf hj,sq_nonneg ‖f‖]

/-- Both true L² graph limits recover the entire native H¹ sequence and its covariant gradient. -/
theorem vectorWeakConnectionLaplacian_recover (g : SmoothRiemannianMetric I M)
    (a : ℕ → TensorH1Compl g 1 0) (f : ℕ → TensorL2 1 0 g) (u v : TensorL2 1 0 g)
    (he : ∀ n, ∀ b : TensorH1Compl g 1 0,
      ⟪tensorCovGradL2Compl g 1 0 (a n),tensorCovGradL2Compl g 1 0 b⟫_ℝ =
        ⟪f n,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ)
    (hu : Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (a n)) atTop (𝓝 u))
    (hf : Tendsto f atTop (𝓝 v)) :
    ∃! a₀ : TensorH1Compl g 1 0,
      TensorH1ComplToTensorL2 g 1 0 a₀ = u ∧
      (∀ b : TensorH1Compl g 1 0,
        ⟪tensorCovGradL2Compl g 1 0 a₀,tensorCovGradL2Compl g 1 0 b⟫_ℝ =
          ⟪v,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ) ∧
      Tendsto a atTop (𝓝 a₀) ∧
      Tendsto (fun n => tensorCovGradL2Compl g 1 0 (a n)) atTop
        (𝓝 (tensorCovGradL2Compl g 1 0 a₀)) := by
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε/2) (half_pos hε)
    refine ⟨max N K,fun m hm n hn => ?_⟩
    have hmn := weak_norm_bound g (a m-a n) (f m-f n) (fun b => by
      simp only [map_sub,inner_sub_left,he])
    rw [dist_eq_norm] at ⊢
    rw [map_sub] at hmn
    have h₁ := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have h₂ := hK m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at h₁ h₂
    linarith
  obtain ⟨a₀,ha₀⟩ := cauchySeq_tendsto_of_complete hc
  have hj : TensorH1ComplToTensorL2 g 1 0 a₀ = u := tendsto_nhds_unique
    (((TensorH1ComplToTensorL2 g 1 0).continuous.tendsto a₀).comp ha₀) hu
  have hN := ((tensorCovGradL2Compl g 1 0).continuous.tendsto a₀).comp ha₀
  refine ⟨a₀,⟨hj,?_,ha₀,hN⟩,?_⟩
  · intro b
    exact tendsto_nhds_unique (hN.inner tendsto_const_nhds)
      ((hf.inner tendsto_const_nhds).congr' (Eventually.of_forall (fun n => (he n b).symm)))
  · intro b hb
    exact vectorH1ToTensorL2_injective g (hb.1.trans hj.symm)

/-- The weak connection Laplacian has a closed actual L² graph. -/
theorem isClosed_vectorWeakConnectionLaplacian_graph (g : SmoothRiemannianMetric I M) :
    IsClosed ((vectorWeakConnectionLaplacian g).graph :
      Set (TensorL2 1 0 g × TensorL2 1 0 g)) := by
  apply IsSeqClosed.isClosed
  intro z l hz hl
  have hrel := fun n => (vectorWeakConnectionLaplacian_graph g _ _).mp (hz n)
  choose a ha he using hrel
  have hu : Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (a n)) atTop (𝓝 l.1) := by
    simpa only [ha,Function.comp_def] using (continuous_fst.tendsto l).comp hl
  obtain ⟨a₀,ha₀,_⟩ := vectorWeakConnectionLaplacian_recover g a (fun n => (z n).2)
    l.1 l.2 he hu ((continuous_snd.tendsto l).comp hl)
  exact (vectorWeakConnectionLaplacian_graph g _ _).mpr ⟨a₀,ha₀.1,ha₀.2.1⟩

/-- The domain restriction in the covariant-adjoint factorization is explicit. -/
theorem vectorWeakConnectionLaplacian_adjoint (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 1 0) (f : TensorL2 1 0 g) :
    (TensorH1ComplToTensorL2 g 1 0 a,f) ∈ (vectorWeakConnectionLaplacian g).graph ↔
      ∃ h : tensorCovGradL2Compl g 1 0 a ∈ (vectorCovariantDerivative g).adjoint.domain,
        (vectorCovariantDerivative g).adjoint ⟨tensorCovGradL2Compl g 1 0 a,h⟩ = f := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := (vectorWeakConnectionLaplacian_graph g _ _).mp h
    have hab : b = a := vectorH1ToTensorL2_injective g hb
    subst b
    have hx : ∀ x : (vectorCovariantDerivative g).domain,
        ⟪f,(x : TensorL2 1 0 g)⟫_ℝ =
          ⟪tensorCovGradL2Compl g 1 0 a,vectorCovariantDerivative g x⟫_ℝ := by
      intro x
      obtain ⟨c,hc,_⟩ := vectorCovariantDerivative_unique_lift g x
      rw [← hc.1,← hc.2.1]
      exact (he c).symm
    refine ⟨LinearPMap.mem_adjoint_domain_of_exists _ ⟨f,hx⟩,?_⟩
    exact LinearPMap.adjoint_apply_eq (dense_vectorCovariantDomain g) _ hx
  · rintro ⟨h,hf⟩
    apply (vectorWeakConnectionLaplacian_graph g _ _).mpr
    refine ⟨a,rfl,fun b => ?_⟩
    have hb : TensorH1ComplToTensorL2 g 1 0 b ∈ (vectorCovariantDerivative g).domain :=
      ⟨b,rfl⟩
    have hpair := LinearPMap.adjoint_isFormalAdjoint (dense_vectorCovariantDomain g)
      ⟨tensorCovGradL2Compl g 1 0 a,h⟩
      ⟨TensorH1ComplToTensorL2 g 1 0 b,hb⟩
    rw [hf] at hpair
    change ⟪f,TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ =
      ⟪tensorCovGradL2Compl g 1 0 a,
        vectorCovariantDerivative g ⟨TensorH1ComplToTensorL2 g 1 0 b,hb⟩⟫_ℝ at hpair
    rw [vectorCovariantDerivative_apply] at hpair
    exact hpair.symm

/-- The entire actual variational relation uniquely determines the partial operator. -/
theorem vectorWeakConnectionLaplacian_unique (g : SmoothRiemannianMetric I M)
    (A : TensorL2 1 0 g →ₗ.[ℝ] TensorL2 1 0 g)
    (hA : ∀ u f : TensorL2 1 0 g, (u,f) ∈ A.graph ↔ VectorWeakConnectionRelation g u f) :
    A = vectorWeakConnectionLaplacian g := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨u,f⟩
  exact (hA u f).trans (vectorWeakConnectionLaplacian_graph g u f).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
