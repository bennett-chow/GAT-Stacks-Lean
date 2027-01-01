import IndexTheory.SpinCIndex.ParameterCoframeHom
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.LocalTrivialization

/-! A parameter-dependent unitary coframe needs only its actual smooth inverse
columns and the original smooth metric to derive the joint forward map. This
works on the original output bundle; no new pullback bundle is selected. -/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.SpinCIndex.ProParameterUnitaryCoframeConsumer

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
  {D : Set (P × M)}

/-- Inner products with the SAME unitary inverse columns reconstruct the
forward coordinates jointly in parameter, output and fiber vector. -/
theorem contMDiffOn_parameterUnitaryCoframe_of_inverse_columns
    (q : P → ∀ y, V y ≃ₗᵢ[ℝ] G)
    (hq : ∀ w : G, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z : P × M => (⟨z.2, (q z.1 z.2).symm w⟩ : TotalSpace F V)) D) :
    ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, G)) n
      (fun z : P × TotalSpace F V => (z.2.proj, q z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ D} := by
  classical
  let b := stdOrthonormalBasis ℝ G
  let W : Set (P × TotalSpace F V) := {z | (z.1, z.2.proj) ∈ D}
  have hbase : ContMDiff (IP.prod (I.prod 𝓘(ℝ, F))) I n
      (fun z : P × TotalSpace F V => z.2.proj) :=
    (Bundle.contMDiff_proj V).comp contMDiff_snd
  have harg : ContMDiff (IP.prod (I.prod 𝓘(ℝ, F))) (IP.prod I) n
      (fun z : P × TotalSpace F V => (z.1, z.2.proj)) :=
    contMDiff_fst.prodMk hbase
  have hcol (i) : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) n
      (fun z : P × TotalSpace F V =>
        (⟨z.2.proj, (q z.1 z.2.proj).symm (b i)⟩ : TotalSpace F V)) W :=
    (hq (b i)).comp harg.contMDiffOn (fun _ hz => hz)
  have hsum : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, G) n
      (fun z : P × TotalSpace F V =>
        ∑ i, inner ℝ ((q z.1 z.2.proj).symm (b i)) z.2.snd • b i) W := by
    intro z hz
    apply ContMDiffWithinAt.sum
    intro i _
    exact ((hcol i z hz).inner_bundle contMDiffWithinAt_snd).smul contMDiffWithinAt_const
  have heq (z : P × TotalSpace F V) : q z.1 z.2.proj z.2.snd =
      ∑ i, inner ℝ ((q z.1 z.2.proj).symm (b i)) z.2.snd • b i := by
    rw [← b.sum_repr (q z.1 z.2.proj z.2.snd)]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.repr_apply_apply]
    congr 1
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (q z.1 z.2.proj).inner_map_map ((q z.1 z.2.proj).symm (b i)) z.2.snd
  exact hbase.contMDiffOn.prodMk (hsum.congr (fun z _ => heq z))

/-- The actual joint inverse evaluation supplies its columns, so a separate
forward-smoothness hypothesis is unnecessary for a unitary coframe. -/
theorem contMDiffOn_parameterUnitaryCoframe_of_inverse_map
    (q : P → ∀ y, V y ≃ₗᵢ[ℝ] G)
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, G))) (I.prod 𝓘(ℝ, F)) n
      (fun z : P × (M × G) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
      {z | (z.1, z.2.1) ∈ D}) :
    ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, G)) n
      (fun z : P × TotalSpace F V => (z.2.proj, q z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ D} := by
  apply contMDiffOn_parameterUnitaryCoframe_of_inverse_columns q
  intro w
  exact hq.comp (contMDiffOn_fst.prodMk (contMDiffOn_snd.prodMk contMDiffOn_const))
    (fun _ hz => hz)

#check @contMDiffOn_parameterUnitaryCoframe_of_inverse_columns
#print axioms contMDiffOn_parameterUnitaryCoframe_of_inverse_columns
#check @contMDiffOn_parameterUnitaryCoframe_of_inverse_map
#print axioms contMDiffOn_parameterUnitaryCoframe_of_inverse_map
end IndexTheory.SpinCIndex.ProParameterUnitaryCoframeConsumer
