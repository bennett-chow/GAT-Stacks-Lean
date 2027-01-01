import RicciFlow.VolumeDichotomy.AmbientRankOneJet
import RicciFlow.VolumeDichotomy.HodgeScaling
import RicciFlow.VolumeDichotomy.RoundLimitJets
import RicciFlow.VolumeDichotomy.PotentialNormalNorm

/-! # The actual projection in the reference metric on scalar-normalized limit charts -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Undoing the lowering with qg gives exactly the original spectral matrix
in the corresponding g-orthonormal frame. The top line is preserved by
positive scaling, even though its eigenvalue changes. -/
theorem reference_projection_in_unscaled_frame (g : SmoothRiemannianMetric I M)
    (q : ℝ) (hq : 0 < q) (e : Fin 3 → SmoothTangentField (I := I) (M := M))
    (hs : ∀ x, horizontalHodgeSectionalMatrix (scaleMetric q hq g) e x ∈ simpleTopProjectionDomain)
    (x : M) (ho : ∀ i j, (scaleMetric q hq g).inner x (e i x) (e j x) = if i = j then 1 else 0)
    (i j : Fin 3) :
    (q⁻¹ • loweredHorizontalTopLine (scaleMetric q hq g) e hs) x
        ![Real.sqrt q • e i x,Real.sqrt q • e j x] =
      topLineProjection (horizontalHodgeSectionalMatrix g (fun k => Real.sqrt q • e k) x) i j := by
  let T := loweredHorizontalTopLine (scaleMetric q hq g) e hs
  let slots : Fin 2 → TangentSpace I x := ![e i x,e j x]
  have hv : ![Real.sqrt q • e i x,Real.sqrt q • e j x] =
      fun k => Real.sqrt q • slots k := by
    funext k
    fin_cases k <;> rfl
  have hmul := (T x).map_smul_univ (fun _ : Fin 2 => Real.sqrt q) slots
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sq_sqrt hq.le,
    smul_eq_mul] at hmul
  change q⁻¹ * (T x) _ = _
  rw [hv, hmul, horizontalHodgeSectionalMatrix_unscale_frame, topLineProjection_pos_smul _ hq,
    ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  exact loweredTopLine_horizontal _ _ _ _ hs x ho i j

variable [I.Boundaryless] [BoundarylessManifold I M]

/-- Local representatives of the unit normal have the same connection jet
at the center. Pointwise shrinker identities and bounded normalized curvature
control this jet in each of the four moving orthonormal directions. -/
theorem potentialNormal_jet_in_adapted_frame
    (g : ℕ → SmoothRiemannianMetric I M) (x : ℕ → M)
    (f : ℕ → C^∞⟮I, M; ℝ⟯) {m : ℝ} (hm : 0 < m)
    (hS : ∀ n, m ≤ metricScalarAt (g n) (x n)) (hdim : Module.finrank ℝ E = 4)
    (hHamilton : ∀ n, metricScalarAt (g n) (x n) + normGradSqFun (g n) (f n) (x n) = f n (x n))
    (hsol : ∀ n (u w : TangentSpace I (x n)), ricciTensor (g n) (x n) u w +
      hessFun (g n) (f n) (x n) u w = (1 / 2 : ℝ) * (g n).inner (x n) u w)
    (hratio : Tendsto (fun n => metricScalarAt (g n) (x n) / f n (x n)) atTop (𝓝 0)) :
    let Q := fun n => metricScalarAt (g n) (x n)
    let G := fun n => scaleMetric (Q n) (hm.trans_le (hS n)) (g n)
    ∀ (v : ℕ → SmoothTangentField (I := I) (M := M))
      (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M))
      (_ : ∀ n, HorizontalOrthonormalFrameAt (G n) (v n) (Y n) (x n))
      (_ : ∀ᶠ n in atTop, (fun y => v n y) =ᶠ[𝓝 (x n)] potentialUnitNormal (G n) (f n))
      {B : ℝ} (_ : ∀ n, curvDerivNorm 0 (G n) (x n) ≤ B) (d : Fin 4),
      Tendsto (fun n => tangentMetricNorm (G n) (x n)
        (metricCov (G n) (fun y => v n y) (x n)
          (normalHorizontalFrame (v n) (Y n) d (x n)))) atTop (𝓝 0) := by
  intro Q G v Y hON hnormal B hB
  let frame n := normalHorizontalFrame (v n) (Y n)
  have he (n : ℕ) (i j : Fin 4) :
      (G n).inner (x n) (frame n i (x n)) (frame n j (x n)) = if i = j then 1 else 0 := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hON n).1
    · rename_i j
      rw [ite_eq_right (Fin.succ_ne_zero j).symm]
      simpa [frame, normalHorizontalFrame] using
        ((G n).symm (x n) (v n (x n)) (Y n _ (x n))).trans ((hON n).2.1 _)
    · simpa [frame, normalHorizontalFrame] using (hON n).2.1 _
    · simpa [frame, normalHorizontalFrame] using (hON n).2.2 _ _
  have hrad (d : Fin 4) := potentialUnitNormal_local_scaled_derivative_norm_tendsto_zero
    g f x hHamilton hsol hm hS (n := 3) hdim (fun n => frame n d (x n))
    (fun n k => frame n k (x n)) hratio he
    (hnormal.mono fun _ h => h.self_of_nhds)
    (Eventually.of_forall fun n => by simpa only [ite_true] using he n d d)
    (C := B) (Eventually.of_forall hB)
  have hfield (n : ℕ)
      (hn : (fun y => v n y) =ᶠ[𝓝 (x n)] potentialUnitNormal (G n) (f n)) :
      metricCov (G n) (fun y => v n y) (x n) =
      (LeviCivita (G n)).toFun (potentialUnitNormal (G n) (f n)) (x n) := by
    have hdv := (v n).contMDiff.mdifferentiableAt (x := x n) (by simp)
    apply (LeviCivita (G n)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hdv _ Filter.univ_mem hn
    apply hdv.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact congrArg (fun w : TangentSpace I y => Bundle.TotalSpace.mk' E y w) hy.symm
  intro d
  apply (hrad d).congr'
  filter_upwards [hnormal] with n hn
  change _ = tangentMetricNorm (G n) (x n)
    (metricCov (G n) (fun y => v n y) (x n) (frame n d (x n)))
  rw [hfield n hn]
  rfl

/-- Both normalized jets on one realized round-flat chart. Curvature bounds
and curvature derivative decay are obtained from convergence of the metrics.
Normal derivative decay follows from the two pointwise shrinker identities
and the matching potential-normal fields on these charts. -/
theorem rankOne_jets_on_roundFlat_chart
    (g : ℕ → SmoothRiemannianMetric I M) (x : ℕ → M)
    (f : ℕ → C^∞⟮I, M; ℝ⟯) {m : ℝ} (hm : 0 < m)
    (hS : ∀ n, m ≤ metricScalarAt (g n) (x n)) (hdim : Module.finrank ℝ E = 4)
    (hHamilton : ∀ n, metricScalarAt (g n) (x n) + normGradSqFun (g n) (f n) (x n) = f n (x n))
    (hsol : ∀ n (u w : TangentSpace I (x n)), ricciTensor (g n) (x n) u w +
      hessFun (g n) (f n) (x n) u w = (1 / 2 : ℝ) * (g n).inner (x n) u w)
    (hratio : Tendsto (fun n => metricScalarAt (g n) (x n) / f n (x n)) atTop (𝓝 0)) :
    let Q := fun n => metricScalarAt (g n) (x n)
    let G := fun n => scaleMetric (Q n) (hm.trans_le (hS n)) (g n)
    ∀ (_ : SmoothRoundFlatLimitChart G x)
      (v : ℕ → SmoothTangentField (I := I) (M := M))
      (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M))
      (hs : ∀ n y, horizontalHodgeSectionalMatrix (G n) (Y n) y ∈ simpleTopProjectionDomain)
      (_ : ∀ n y, HorizontalOrthonormalFrameAt (G n) (v n) (Y n) y)
      (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
      (_ : ∀ n i, basis n i = normalHorizontalFrame (v n) (Y n) i (x n))
      (_ : ∀ n d, SynchronousHorizontalAlongAt (G n)
        (normalHorizontalFrame (v n) (Y n) d) (v n) (Y n) (x n))
      (_ : ∀ n y, v n y = potentialUnitNormal (G n) (f n) y)
      {a : ℝ} (_ : 0 < a)
      (_ : Tendsto (fun n => horizontalHodgeSectionalMatrix (G n) (Y n) (x n))
        atTop (𝓝 (rankOneDiagonal a))),
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun n => (Q n)^(-(1 : ℝ)-(j : ℝ)/2) *
      curvDerivNorm j (g n) (x n)) atTop (𝓝 0)) ∧
      Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
        (metricNabla0S (g n) ((Q n)⁻¹ • loweredHorizontalTopLine (G n) (Y n) (hs n)) (x n))) /
          Real.sqrt (Q n)) atTop (𝓝 0) := by
  intro Q G chart v Y hs hON basis hbasis hsync hnormal a ha hmatrix
  obtain ⟨⟨B, hB⟩, hzero⟩ := chart.curvature_jets
  constructor
  · intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [show j = k+1 by omega]
    apply (hzero k).congr'
    exact Eventually.of_forall fun n => curvatureDerivativeNorm_scale_rpow _ _ _ _ _
  · have hrad' := potentialNormal_jet_in_adapted_frame g x f hm hS hdim hHamilton hsol
      hratio v Y (fun n => hON n (x n))
      (Eventually.of_forall fun n => Eventually.of_forall (hnormal n)) hB
    exact normalized_loweredHorizontalTopLine_nabla_norm_tendsto_zero g G Q
      (fun n => hm.trans_le (hS n)) (fun _ => rfl)
      v Y x hs hON basis hbasis hsync hrad' hB
      (hzero 0) ha hmatrix

end RicciFlow.VolumeDichotomy
