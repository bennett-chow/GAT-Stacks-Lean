import Continuation.SignatureTransportMetric.ChartPairing

/-! Original chart metric pairing calculus along curves. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
lemma chartSectionCoord_hasDerivAt
    {X : ℝ → E} {Xprime : ℝ → E} {t : ℝ} (i : Fin (Module.finrank ℝ E))
    (hX : HasDerivAt X (Xprime t) t) :
    HasDerivAt (chartSectionCoord (E := E) X i)
      (chartCoord (E := E) i (Xprime t)) t := by
  set L : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      E).coord i) with hL_def
  have hLapply : ∀ v : E, L v = chartCoord (E := E) i v := by
    intro v
    rw [hL_def]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rfl
  have hcomp : HasDerivAt (fun s : ℝ => L (X s)) (L (Xprime t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hX
  have hfun : (fun s : ℝ => L (X s)) = chartSectionCoord (E := E) X i := by
    funext s; rw [hLapply, chartSectionCoord_def]
  rw [hfun, hLapply] at hcomp
  exact hcomp

lemma fderiv_chartGramOnE_eq_sum_partialDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y v : E) :
    fderiv ℝ (chartGramOnE (I := I) g α i j) y v =
      ∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k v *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I)
            g α i j) y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      chartCoord (E := E) k v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

lemma chartGramOnE_comp_chartCurve_hasDerivAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (i j : Fin (Module.finrank ℝ E)) {uPrime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k (uPrime t) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I)
            g α i j)
            (chartCurve (I := I) α γ t)) t := by
  classical
  have hG_cd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (extChartAt I α).target := chartGramOnE_contDiffOn (I := I) g α i j
  have hG_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g α i j)
      (chartCurve (I := I) α γ t) := by
    have hint : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
        (interior (extChartAt I α).target) := hG_cd.mono interior_subset
    have hnhd : interior (extChartAt I α).target ∈
        𝓝 (chartCurve (I := I) α γ t) := isOpen_interior.mem_nhds hmem
    exact (hint.contDiffAt hnhd).differentiableAt (by simp)
  have hchain : HasDerivAt
      (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (fderiv ℝ (chartGramOnE (I := I) g α i j) (chartCurve (I := I) α γ t)
        (uPrime t)) t :=
    (hG_diff.hasFDerivAt.comp_hasDerivAt t huPrime)
  rw [fderiv_chartGramOnE_eq_sum_partialDeriv (I := I) g α i j] at hchain
  exact hchain

theorem chartGramAlongCurve_hasDerivAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivAt V (Vprime t) t) (hW : HasDerivAt W (Wprime t) t) :
    HasDerivAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I
                  := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      t := by
  classical
  have hterm : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivAt
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s))
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I
                  := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))
        t := by
    intro i j
    have hG := chartGramOnE_comp_chartCurve_hasDerivAt (I := I) g α γ i j huPrime hmem
    have hVi : HasDerivAt (fun s => chartCoord (E := E) i (V s))
        (chartCoord (E := E) i (Vprime t)) t :=
      chartSectionCoord_hasDerivAt (X := V) (Xprime := Vprime) i hV
    have hWj : HasDerivAt (fun s => chartCoord (E := E) j (W s))
        (chartCoord (E := E) j (Wprime t)) t :=
      chartSectionCoord_hasDerivAt (X := W) (Xprime := Wprime) j hW
    have hGV := hG.mul hVi
    have hGVW := hGV.mul hWj
    refine (hGVW.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun s => by
        change chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
            chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s) =
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
            chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)
        rfl
    · change
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I
                  := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) +
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (Vprime t)) * chartCoord (E := E) j (W t) +
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t) = _
      ring
  have hsum : HasDerivAt
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I
                  := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      t :=
    HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ => hterm i j))
  have hfun : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      = (fun s => chartGramAlongCurve (I := I) g α γ V W s) := by
    funext s
    rw [chartGramAlongCurve_def]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_apply]
  rw [hfun] at hsum
  exact hsum

end DifferentialGeometry.Geometry.Riemannian.AlongCurve
