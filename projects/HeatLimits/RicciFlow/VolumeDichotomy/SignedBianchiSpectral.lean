/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiAxial
import RicciFlow.VolumeDichotomy.SignedTopField
import RicciFlow.VolumeDichotomy.SignedPlaneTensorConstruction
import RicciFlow.VolumeDichotomy.CenteredAmbientRicciLimit
import DifferentialGeometry.Tensor.RSTensor.OutputLowering

/-! # The actual top spectral field is an ambient tensor eigenfield -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor_pair_second_sum {ι : Type*} [Fintype ι] (x : M)
    (A : Tensor0SSpace 2 I x) (U : TangentSpace I x) (v : ι → TangentSpace I x) :
    A ![U,∑ i, v i] = ∑ i, A ![U,v i] := by
  classical
  have hup (W : TangentSpace I x) : Function.update ![U,0] (1 : Fin 2) W = ![U,W] := by
    ext a
    fin_cases a <;> simp
  change A.toMultilinearMap ![U,∑ i, v i] = ∑ i, A.toMultilinearMap ![U,v i]
  simpa only [hup] using A.toMultilinearMap.map_update_sum Finset.univ (1 : Fin 2) v ![U,0]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor_pair_second_smul (x : M) (A : Tensor0SSpace 2 I x)
    (U V : TangentSpace I x) (c : ℝ) : A ![U,c • V] = c * A ![U,V] := by
  have hup (W : TangentSpace I x) : Function.update ![U,0] (1 : Fin 2) W = ![U,W] := by
    ext a
    fin_cases a <;> simp
  simpa only [hup, smul_eq_mul] using A.map_update_smul ![U,0] (1 : Fin 2) c V

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor_pair_first_basis {ι : Type*} [Fintype ι] (x : M)
    (A : Tensor0SSpace 2 I x) (b : Module.Basis ι ℝ (TangentSpace I x))
    (U V : TangentSpace I x) : A ![U,V] = ∑ i, b.repr U i * A ![b i,V] := by
  have hv (W Z : TangentSpace I x) :
      (fun a : Fin 2 => if a = 0 then W else Z) = ![W,Z] := by
    ext a
    fin_cases a <;> simp
  simpa only [hv] using tensor02_expand A b U V

/-- The actual horizontal Hodge coefficient eigenvector gives the full
ambient covector equation. The normal direction is killed by the true zero
extension, rather than silently omitted from the test vector. -/
theorem signedPlaneTensor_eigen_covector_of_principal_coefficients
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = ν x) (u : Fin 3 → ℝ) (w : ℝ)
    (he : pointwiseHorizontalHodgeMatrix g x (fun j => b j.succ) *ᵥ u = w • u)
    (U : TangentSpace I x) :
    signedPlaneTensor g ν x ![U,∑ j, u j • b j.succ] =
      w * g.inner x U (∑ j, u j • b j.succ) := by
  classical
  let n := ∑ j, u j • b j.succ
  have hν : g.inner x (ν x) (ν x) = 1 := by rw [← hb]; simpa using ho 0 0
  have hbase (i : Fin 4) : signedPlaneTensor g ν x ![b i,n] = w * g.inner x (b i) n := by
    induction i using Fin.cases with
    | zero =>
        rw [hb, signedPlaneTensor, normalComplementTwoTensor_normal_first g ν _ x hν]
        have hn : g.inner x (ν x) n = 0 := by
          simp [n, ← hb, map_sum, map_smul, ho, Ne.symm (Fin.succ_ne_zero _)]
        rw [hn, mul_zero]
    | succ i =>
        change signedPlaneTensor g ν x ![b i.succ,∑ j, u j • b j.succ] = _
        rw [tensor_pair_second_sum]
        simp_rw [tensor_pair_second_smul,
          signedPlaneTensor_eq_horizontalHodgeMatrix g ν x b ho hb]
        have hi := congrFun he i
        change (∑ j, pointwiseHorizontalHodgeMatrix g x (fun j => b j.succ) i j * u j) =
          w * u i at hi
        have hn : g.inner x (b i.succ) n = u i := by
          simp [n, map_sum, map_smul, ho, Fin.succ_inj]
        rw [hn]
        simpa only [mul_comm] using hi
  rw [tensor_pair_first_basis x (signedPlaneTensor g ν x) b U n]
  simp_rw [hbase]
  have hrepr : (∑ i, b.repr U i • b i) = U := b.sum_repr U
  calc
    _ = w * g.inner x (∑ i, b.repr U i • b i) n := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hrepr]

/-- Local Hodge eigen-coefficients in the actual horizontal orthonormal frame
supply the ambient tensor eigenrelation needed by the Bianchi calculation. -/
theorem signedPlaneTensor_top_field_eigen_germ
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b0 : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b0)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (w : C^∞⟮I, M; ℝ⟯)
    (he : ∀ᶠ y in 𝓝 x, horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ
      (fun j => u j y) = w y • (fun j => u j y)) :
    ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      signedPlaneTensor g G.normal y ![V,topCoefficientsField G.horizontal u y] =
        w y * g.inner y V (topCoefficientsField G.horizontal u y) := by
  filter_upwards [he, G.orthonormal_germ] with y hy hON
  let F : Fin 4 → TangentSpace I y := Fin.cons (G.normal y) (fun j => G.horizontal j y)
  have hF (i j : Fin 4) : g.inner y (F i) (F j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
    · simpa [F] using hON.1
    · simpa [F, g.symm y (G.normal y) (G.horizontal q y), Ne.symm (Fin.succ_ne_zero q)]
        using hON.2.1 q
    · simpa [F, Fin.succ_ne_zero p] using hON.2.1 p
    · simpa [F] using hON.2.2 p q
  obtain ⟨B,hB⟩ := basis_of_orthonormal_four_frame g y hdim F hF
  have ho (i j : Fin 4) : g.inner y (B i) (B j) = if i = j then 1 else 0 := by
    rw [hB, hB, hF]
  have hb : B 0 = G.normal y := by simpa [F] using hB 0
  have hmat : pointwiseHorizontalHodgeMatrix g y (fun j => B j.succ) =
      horizontalHodgeSectionalMatrix g G.horizontal y := by
    ext i j
    simp only [pointwiseHorizontalHodgeMatrix, horizontalHodgeSectionalMatrix,
      hB, F, Fin.cons_succ]
  have hsum : (∑ j, u j y • B j.succ) = topCoefficientsField G.horizontal u y := by
    simp only [hB, F, Fin.cons_succ, topCoefficientsField, ContMDiffSection.coeFn_mk]
  intro V
  have hs := signedPlaneTensor_eigen_covector_of_principal_coefficients g G.normal y B ho hb
    (fun j => u j y) (w y) (by rw [hmat]; exact hy) V
  simpa only [hsum] using hs

end RicciFlow.VolumeDichotomy
