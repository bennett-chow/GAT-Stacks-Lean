import IndexTheory.Analysis.FibreTransport

/-! # Kernel transposition for a continuous positive fibre pairing

Received from the OSO parametrix assembly development (lp1).
-/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace IndexTheory

namespace FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)

/-- **The `P`-transpose of a kernel**: `Kᵀ_τ(x, z) = B_x⁻¹ (B_z K_τ(z, x) B_x⁻¹)† B_z`, so that
`P_x(a, Kᵀ_τ(x, z) b) = P_z(K_τ(z, x) a, b)`. -/
def transposeKernel (K : ℝ → X → X → (V →L[ℝ] V)) (τ : ℝ) (x z : X) : V →L[ℝ] V :=
  (Binv hP x).comp ((ContinuousLinearMap.adjoint
    (((B hP z).comp (K τ z x)).comp (Binv hP x))).comp (B hP z))

theorem transposeKernel_dual (K : ℝ → X → X → (V →L[ℝ] V)) (τ : ℝ) (x z : X) (a b : V) :
    P x a (transposeKernel hP K τ x z b) = P z (K τ z x a) b := by
  rw [← inner_B hP, ← inner_B hP]
  simp only [transposeKernel, ContinuousLinearMap.comp_apply, B_Binv]
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.comp_apply, Binv_B]

theorem continuousOn_transposeKernel {K : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X × X => transposeKernel hP K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hsw : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.2 q.2.1) (Ioi 0 ×ˢ univ) :=
    hK.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd))).continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
  have hBz : Continuous fun q : ℝ × X × X => B hP q.2.2 :=
    (continuous_B hP).comp (continuous_snd.comp continuous_snd)
  have hBix : Continuous fun q : ℝ × X × X => Binv hP q.2.1 :=
    (continuous_Binv hP).comp (continuous_fst.comp continuous_snd)
  have hM : ContinuousOn (fun q : ℝ × X × X =>
      ((B hP q.2.2).comp (K q.1 q.2.2 q.2.1)).comp (Binv hP q.2.1)) (Ioi 0 ×ˢ univ) :=
    (hBz.continuousOn.clm_comp hsw).clm_comp hBix.continuousOn
  have hadj : ContinuousOn (fun q : ℝ × X × X => ContinuousLinearMap.adjoint
      (((B hP q.2.2).comp (K q.1 q.2.2 q.2.1)).comp (Binv hP q.2.1))) (Ioi 0 ×ˢ univ) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Fib V) (F := Fib V)).continuous.comp_continuousOn hM
  exact hBix.continuousOn.clm_comp (hadj.clm_comp hBz.continuousOn)

end FibreTransport

end IndexTheory
