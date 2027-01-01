import RicciFlow.VolumeDichotomy.HorizontalProjectionJet
import RicciFlow.VolumeDichotomy.RankOneHorizontalLine
import RicciFlow.VolumeDichotomy.LoweredTopLine

/-! # Ambient jets from adapted-frame coefficients

The tensor is a genuine smooth covariant two-tensor. The radial frame errors
are estimated from its contraction bound and the actual covariant derivative
of the normal. No convergence of connection contractions is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
/-- In an adapted frame, a horizontal connection term is killed by the normal
kernel; a normal connection term is bounded by the derivative of the normal. -/
theorem adapted_projector_connection_bound
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (frame : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : ∀ i, tangentMetricNorm g x (frame i x) = 1)
    (hnormal : ∀ w, A x ![frame 0 x, w] = 0 ∧ A x ![w, frame 0 x] = 0)
    (hcontract : ∀ u v, |A x ![u, v]| ≤ tangentMetricNorm g x u * tangentMetricNorm g x v)
    (hsync : ∀ d i, i ≠ 0 → ∃ a : ℝ,
      metricCov g (fun y => frame i y) x (frame d x) = a • frame 0 x)
    (d i j : Fin 4) :
    |A x ![metricCov g (fun y => frame i y) x (frame d x), frame j x]| ≤
      tangentMetricNorm g x (metricCov g (fun y => frame 0 y) x (frame d x)) ∧
    |A x ![frame i x, metricCov g (fun y => frame j y) x (frame d x)]| ≤
      tangentMetricNorm g x (metricCov g (fun y => frame 0 y) x (frame d x)) := by
  constructor
  · by_cases hi : i = 0
    · subst i
      simpa only [hunit, mul_one] using hcontract
        (metricCov g (fun y => frame 0 y) x (frame d x)) (frame j x)
    · obtain ⟨a, ha⟩ := hsync d i hi
      rw [ha]
      have hm := (A x).map_update_smul ![frame 0 x, frame j x] (0 : Fin 2) a (frame 0 x)
      have hs : Function.update ![frame 0 x, frame j x] 0 (a • frame 0 x) =
          ![a • frame 0 x, frame j x] := by ext k; fin_cases k <;> simp
      have ht : Function.update ![frame 0 x, frame j x] 0 (frame 0 x) =
          ![frame 0 x, frame j x] := by ext k; fin_cases k <;> simp
      rw [hs, ht, (hnormal _).1] at hm
      simp only [smul_zero] at hm
      rw [hm, abs_zero]
      exact Real.sqrt_nonneg _
  · by_cases hj : j = 0
    · subst j
      simpa only [hunit, one_mul] using hcontract
        (frame i x) (metricCov g (fun y => frame 0 y) x (frame d x))
    · obtain ⟨a, ha⟩ := hsync d j hj
      rw [ha]
      have hm := (A x).map_update_smul ![frame i x, frame 0 x] (1 : Fin 2) a (frame 0 x)
      have hs : Function.update ![frame i x, frame 0 x] 1 (a • frame 0 x) =
          ![frame i x, a • frame 0 x] := by ext k; fin_cases k <;> simp
      have ht : Function.update ![frame i x, frame 0 x] 1 (frame 0 x) =
          ![frame i x, frame 0 x] := by ext k; fin_cases k <;> simp
      rw [hs, ht, (hnormal _).2] at hm
      simp only [smul_zero] at hm
      rw [hm, abs_zero]
      exact Real.sqrt_nonneg _

/-- Actual ambient covariant jets vanish when all moving coefficients have
vanishing derivatives and the adapted normal has vanishing covariant jet.
This is an intrinsic tensor norm, not a norm of a coordinate matrix. -/
theorem adapted_projector_nabla_norm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (A : ℕ → Tensor0SField (I := I) (M := M) ∞ 2)
    (frame : ℕ → Fin 4 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hframe : ∀ n i, basis n i = frame n i (x n))
    (horth : ∀ n i j, (g n).inner (x n) (basis n i) (basis n j) = if i = j then 1 else 0)
    (hnormal : ∀ n w, A n (x n) ![frame n 0 (x n), w] = 0 ∧
      A n (x n) ![w, frame n 0 (x n)] = 0)
    (hcontract : ∀ n u v, |A n (x n) ![u, v]| ≤
      tangentMetricNorm (g n) (x n) u * tangentMetricNorm (g n) (x n) v)
    (hsync : ∀ n d i, i ≠ 0 → ∃ a : ℝ,
      metricCov (g n) (fun y => frame n i y) (x n) (frame n d (x n)) =
        a • frame n 0 (x n))
    (hcoeff : ∀ d i j, Tendsto (fun n => mvfderiv (I := I)
      (fun y => A n y ![frame n i y, frame n j y]) (x n) (frame n d (x n))) atTop (𝓝 0))
    (hradial : ∀ d, Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n d (x n)))) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (A n) (x n)))) atTop (𝓝 0) := by
  let D : ℕ → ℝ := fun n => ∑ d : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    |mvfderiv (I := I) (fun y => A n y ![frame n i y, frame n j y])
      (x n) (frame n d (x n))|
  let R : ℕ → ℝ := fun n => ∑ d : Fin 4, tangentMetricNorm (g n) (x n)
    (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n d (x n)))
  have hD (n) : 0 ≤ D n := by dsimp [D]; positivity
  have hR (n) : 0 ≤ R n := by dsimp [R, tangentMetricNorm]; positivity
  have hDl : Tendsto D atTop (𝓝 0) := by
    simpa [D] using tendsto_finsetSum Finset.univ (fun d _ =>
      tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finsetSum Finset.univ (fun j _ => (hcoeff d i j).abs)))
  have hRl : Tendsto R atTop (𝓝 0) := by
    simpa [R] using tendsto_finsetSum Finset.univ (fun d _ => hradial d)
  have hcb (n) (d i j : Fin 4) : |mvfderiv (I := I)
      (fun y => A n y ![frame n i y, frame n j y]) (x n) (frame n d (x n))| ≤ D n := by
    dsimp [D]
    calc
      _ ≤ ∑ k : Fin 4, |mvfderiv (I := I)
          (fun y => A n y ![frame n i y, frame n k y]) (x n) (frame n d (x n))| :=
        Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ l : Fin 4, ∑ k : Fin 4, |mvfderiv (I := I)
          (fun y => A n y ![frame n l y, frame n k y]) (x n) (frame n d (x n))| :=
        Finset.single_le_sum (f := fun l : Fin 4 => ∑ k : Fin 4,
          |mvfderiv (I := I) (fun y => A n y ![frame n l y, frame n k y])
            (x n) (frame n d (x n))|)
          (fun l _ => Finset.sum_nonneg (fun k _ => abs_nonneg _)) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun l : Fin 4 => ∑ i : Fin 4, ∑ j : Fin 4,
          |mvfderiv (I := I) (fun y => A n y ![frame n i y, frame n j y])
            (x n) (frame n l (x n))|)
        (fun l _ => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun m _ => abs_nonneg _)))
          (Finset.mem_univ d)
  have hrb (n) (d : Fin 4) : tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n d (x n))) ≤ R n := by
    dsimp [R, tangentMetricNorm]
    exact Finset.single_le_sum (f := fun k : Fin 4 => Real.sqrt ((g n).inner (x n)
      (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n k (x n)))
      (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n k (x n)))))
      (fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ d)
  have hu (n) (i : Fin 4) : tangentMetricNorm (g n) (x n) (frame n i (x n)) = 1 := by
    dsimp [tangentMetricNorm]
    rw [← hframe, horth]
    norm_num
  have hb (n) : Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (A n) (x n))) ≤ 8 * (D n + 2 * R n) := by
    apply metricNabla_norm_le_moving_frame (g n) (A n) (frame n) (x n)
      (basis n) (hframe n) (horth n) (hD n) (hR n) (hcb n)
    · intro d i j
      exact ((adapted_projector_connection_bound (g n) (A n) (frame n) (x n)
        (hu n) (hnormal n) (hcontract n) (hsync n) d i j).1).trans (hrb n d)
    · intro d i j
      exact ((adapted_projector_connection_bound (g n) (A n) (frame n) (x n)
        (hu n) (hnormal n) (hcontract n) (hsync n) d i j).2).trans (hrb n d)
  have hl : Tendsto (fun n => 8 * (D n + 2 * R n)) atTop (𝓝 0) := by
    simpa using (hDl.add (hRl.const_mul 2)).const_mul 8
  exact squeeze_zero (fun n => Real.sqrt_nonneg _) hb hl


/-- The actual normal followed by the three actual horizontal vector fields. -/
def normalHorizontalFrame (v : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) :
    Fin 4 → SmoothTangentField (I := I) (M := M) := Fin.cons v Y

private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

private def matrixEntry (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Coefficient form of the genuine vector-valued spectral derivative. -/
theorem horizontalTopLineProjection_entry_jet_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 (rankOneDiagonal a))) (i j : Fin 3) :
    Tendsto (fun n => mvfderiv (I := I)
      (fun y => topLineProjection (horizontalHodgeSectionalMatrix (g n) (Y n) y) i j)
        (x n) (X n (x n))) atTop (𝓝 0) := by
  have h := horizontalTopLineProjection_derivative_tendsto_zero
    g X v Y x hframe hsync hX hB hjet hradial ha hmatrix
  have he := ((matrixEntry i j).continuous.tendsto 0).comp h
  have hsmooth := ((topLineProjection_contDiffAt_rankOne ha).1.of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hevent : ∀ᶠ n in atTop, DifferentiableAt ℝ topLineProjection
      (horizontalHodgeSectionalMatrix (g n) (Y n) (x n)) := by
    filter_upwards [hmatrix.eventually hsmooth] with n hn
    exact hn.differentiableAt (by simp)
  apply (show Tendsto (fun n => matrixEntry i j
    (mvfderiv (I := I) (fun y => topLineProjection
      (horizontalHodgeSectionalMatrix (g n) (Y n) y)) (x n) (X n (x n))))
      atTop (𝓝 0) from by simpa only [Function.comp_def, map_zero] using he).congr'
  filter_upwards [hevent] with n hn
  have hf := hn.mdifferentiableAt.comp (x n)
    ((horizontalHodgeSectionalMatrix_contMDiffAt (g n) (Y n) (x n)).mdifferentiableAt (by simp))
  have hc := mvfderiv_comp_apply
    (f := fun y => topLineProjection (horizontalHodgeSectionalMatrix (g n) (Y n) y))
    (g := matrixEntry i j) (x n) (matrixEntry i j).mdifferentiableAt hf (X n (x n))
  rw [mvfderiv_eq_fderiv, (matrixEntry i j).fderiv] at hc
  exact hc.symm



/-- The smooth ambient tensor obtained by lowering the canonical horizontal
spectral projection and extending it by zero on the normal line. -/
def loweredHorizontalTopLine (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (hs : ∀ y, horizontalHodgeSectionalMatrix g Y y ∈ simpleTopProjectionDomain) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  loweredTopLine g Y (horizontalHodgeSectionalMatrix g Y)
    (fun y => horizontalHodgeSectionalMatrix_contMDiffAt g Y y) hs

/-- The actual lowered curvature-line projector has vanishing ambient covariant
jet. Its coefficient derivatives are produced from the ambient curvature jet,
the spectral gap, and the normal jet, rather than assumed. The manifold may be
an open adapted patch; orthonormality is required throughout that patch. -/
theorem loweredHorizontalTopLine_nabla_norm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hs : ∀ n y, horizontalHodgeSectionalMatrix (g n) (Y n) y ∈ simpleTopProjectionDomain)
    (hON : ∀ n y, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hbasis : ∀ n i, basis n i = normalHorizontalFrame (v n) (Y n) i (x n))
    (hsync : ∀ n d, SynchronousHorizontalAlongAt (g n)
      (normalHorizontalFrame (v n) (Y n) d) (v n) (Y n) (x n))
    (hradial : ∀ d, Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n)
        (normalHorizontalFrame (v n) (Y n) d (x n)))) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 (rankOneDiagonal a))) :
    Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (loweredHorizontalTopLine (g n) (Y n) (hs n)) (x n))))
        atTop (𝓝 0) := by
  let A := fun n => loweredHorizontalTopLine (g n) (Y n) (hs n)
  let frame := fun n => normalHorizontalFrame (v n) (Y n)
  have horth (n) (i j : Fin 4) :
      (g n).inner (x n) (basis n i) (basis n j) = if i = j then 1 else 0 := by
    rw [hbasis, hbasis]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hON n (x n)).1
    · rename_i j
      have hz : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [normalHorizontalFrame, hz] using
        ((g n).symm (x n) (v n (x n)) (Y n _ (x n))).trans ((hON n (x n)).2.1 _)
    · simpa [normalHorizontalFrame] using (hON n (x n)).2.1 _
    · simpa [normalHorizontalFrame] using (hON n (x n)).2.2 _ _
  have hleft (n) (y) (w : TangentSpace I y) : A n y ![v n y, w] = 0 :=
    (loweredTopLine_normal (g n) (Y n) _ _ (hs n) y (v n y) w ((hON n y).2.1)).1
  have hright (n) (y) (w : TangentSpace I y) : A n y ![w, v n y] = 0 :=
    (loweredTopLine_normal (g n) (Y n) _ _ (hs n) y (v n y) w ((hON n y).2.1)).2
  have hhor (n) (y) (i j : Fin 3) :
      A n y ![Y n i y, Y n j y] =
        topLineProjection (horizontalHodgeSectionalMatrix (g n) (Y n) y) i j :=
    loweredTopLine_horizontal (g n) (Y n) _ _ (hs n) y ((hON n y).2.2) i j
  have hu (n) (d) : tangentMetricNorm (g n) (x n) (frame n d (x n)) ≤ 1 := by
    change Real.sqrt _ ≤ 1
    rw [← hbasis, horth]
    norm_num
  have hc (d i j : Fin 4) : Tendsto (fun n => mvfderiv (I := I)
      (fun y => A n y ![frame n i y, frame n j y]) (x n) (frame n d (x n))) atTop (𝓝 0) := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp only [frame, normalHorizontalFrame, Fin.cons_zero, hleft, mvfderiv_const, zero_apply]
      exact tendsto_const_nhds
    · simp only [frame, normalHorizontalFrame, Fin.cons_zero, Fin.cons_succ,
        hleft, mvfderiv_const, zero_apply]
      exact tendsto_const_nhds
    · simp only [frame, normalHorizontalFrame, Fin.cons_zero, Fin.cons_succ,
        hright, mvfderiv_const, zero_apply]
      exact tendsto_const_nhds
    · simp only [frame, normalHorizontalFrame, Fin.cons_succ, hhor]
      exact horizontalTopLineProjection_entry_jet_tendsto_zero g (fun n => frame n d) v Y x
        (fun n => hON n (x n)) (fun n => hsync n d) (fun n => hu n d)
        hB hjet (hradial d) ha hmatrix _ _
  apply adapted_projector_nabla_norm_tendsto_zero g A frame x basis hbasis horth
  · intro n w
    exact ⟨hleft n (x n) w, hright n (x n) w⟩
  · intro n u w
    exact loweredTopLine_contraction (g n) (Y n) _ _ (hs n) (x n) ((hON n (x n)).2.2) u w
  · intro n d i hi
    cases i using Fin.cases
    · exact (hi rfl).elim
    · exact ⟨_, hsync n d _⟩
  · exact hc
  · exact hradial



/-- The preceding geometric theorem in the original metric normalization.
The inverse scalar rescales the lowered tensor, while its endomorphism remains
the same orthogonal projection. No ambient projector jet is assumed. -/
theorem normalized_loweredHorizontalTopLine_nabla_norm_tendsto_zero
    (g₀ g : ℕ → SmoothRiemannianMetric I M) (Q : ℕ → ℝ)
    (hQ : ∀ n, 0 < Q n)
    (hscale : ∀ n, g n = scaleMetric (Q n) (hQ n) (g₀ n))
    (v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hs : ∀ n y, horizontalHodgeSectionalMatrix (g n) (Y n) y ∈ simpleTopProjectionDomain)
    (hON : ∀ n y, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hbasis : ∀ n i, basis n i = normalHorizontalFrame (v n) (Y n) i (x n))
    (hsync : ∀ n d, SynchronousHorizontalAlongAt (g n)
      (normalHorizontalFrame (v n) (Y n) d) (v n) (Y n) (x n))
    (hradial : ∀ d, Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n)
        (normalHorizontalFrame (v n) (Y n) d (x n)))) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 (rankOneDiagonal a))) :
    Tendsto (fun n => Real.sqrt (normSq0S (g₀ n) (x n) 3
      (metricNabla0S (g₀ n)
        ((Q n)⁻¹ • loweredHorizontalTopLine (g n) (Y n) (hs n)) (x n))) /
          Real.sqrt (Q n)) atTop (𝓝 0) := by
  have h := loweredHorizontalTopLine_nabla_norm_tendsto_zero
    g v Y x hs hON basis hbasis hsync hradial hB hjet ha hmatrix
  apply h.congr
  intro n
  have he : Q n • ((Q n)⁻¹ • loweredHorizontalTopLine (g n) (Y n) (hs n)) =
      loweredHorizontalTopLine (g n) (Y n) (hs n) := by
    rw [smul_smul, mul_inv_cancel₀ (hQ n).ne', one_smul]
  have hn := loweredProjection_nabla_norm_scale (g₀ n) (Q n) (hQ n)
    ((Q n)⁻¹ • loweredHorizontalTopLine (g n) (Y n) (hs n)) (x n)
  rw [← hscale n, he] at hn
  exact hn

end RicciFlow.VolumeDichotomy
