import Continuation.SignatureTransportMetric.ChartDerivative
import Continuation.SignatureTransportMetric.MetricCoefficients

/-! Original chart metric pairing calculus along curves. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
lemma chartCoord_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M) (v w y : E)
    (l : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) l
        (chartChristoffelContraction (I := I) g α v w y) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j l y *
          chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  rw [chartChristoffelContraction_def, chartCoord, map_sum, Finsupp.finsetSum_apply]
  have hbasis : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) l = if k = l then 1 else
        0 := by
    intro k
    classical
    exact (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply k l
  calc
    ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) l
      = ∑ k : Fin (Module.finrank ℝ E),
          (∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k) l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j l y *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
        rw [Finset.sum_eq_single l]
        · rw [hbasis l]; simp
        · intro k _ hkl; rw [hbasis k, ite_eq_right hkl]; ring
        · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma sum4_swap_outer_inner {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  classical
  have e1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  have e2 : (∑ a, ∑ b, ∑ d, ∑ c, f a b c d)
      = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have e3 : (∑ a, ∑ d, ∑ b, ∑ c, f a b c d)
      = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
  have e4 : (∑ d, ∑ a, ∑ b, ∑ c, f a b c d)
      = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have g1 : (∑ a, ∑ b, ∑ c, f a b c d) = ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_comm
    have g2 : (∑ b, ∑ a, ∑ c, f a b c d) = ∑ b, ∑ c, ∑ a, f a b c d :=
      Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    exact g1.trans g2
  exact e1.trans (e2.trans (e3.trans e4))

private lemma sum3_swap_outer_inner {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  classical
  have e1 : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have e2 : (∑ a, ∑ c, ∑ b, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
  have e3 : (∑ c, ∑ a, ∑ b, f a b c) = ∑ c, ∑ b, ∑ a, f a b c :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  exact e1.trans (e2.trans e3)

theorem chartGramAlongCurve_hasDerivAt_covariant
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivAt V (Vprime t) t) (hW : HasDerivAt W (Wprime t) t) :
    HasDerivAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      ((∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α l j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) l
              (Vprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (V t) (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) j (W t))
        + (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i l (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (V t) *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (W t) (chartCurve (I := I) α γ t))))
      t := by
  classical
  have hbase := chartGramAlongCurve_hasDerivAt (I := I) g α γ V W
    huPrime hmem hV hW
  set u := chartCurve (I := I) α γ t with hu_def
  set G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartGramOnE (I := I) g α i j u with hG_def
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun i j l => chartChristoffel (I := I) g α i j l u with hΓ_def
  set Vc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (V t) with hVc
  set Wc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (W t) with hWc
  set uc : Fin (Module.finrank ℝ E) → ℝ := fun k => chartCoord (E := E) k (uPrime t) with huc
  set Vpc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (Vprime t) with hVpc
  set Wpc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (Wprime t) with hWpc
  have hGsymm : ∀ a b : Fin (Module.finrank ℝ E), G a b = G b a := by
    intro a b; simp only [hG_def]; exact chartGramOnE_symm (I := I) g α a b u
  have hmc : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α
        i j) u =
        (∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i) := by
    intro i j k
    exact DifferentialGeometry.Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split
      (I := I) g α i j k hmem
  have hcovV : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u)
        = Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (V t) u]
  have hcovW : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u)
        = Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (W t) u]
  have hval :
      (∑ l, ∑ j, G l j * chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
        + (∑ i, ∑ l, G i l * Vc i *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j
            + G i j * Vpc i * Wc j
            + G i j * Vc i * Wpc j)) := by
    rw [show
        (∑ l, ∑ j, G l j * chartCoord (E := E) l
            (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
          = ∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j from
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => by rw [hcovV l]))]
    rw [show
        (∑ i, ∑ l, G i l * Vc i * chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
          = ∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by rw [hcovW l]))]
    rw [show
        (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
          = ∑ i, ∑ j,
            ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
                Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        simp only [hmc i j]))]
    have hLHS :
        (∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j))
        = (∑ l, ∑ j, G l j * Vpc l * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * Wpc l)
          + (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j)) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    have hRHS :
        (∑ i, ∑ j,
          ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
        = (∑ i, ∑ j, G i j * Vpc i * Wc j)
          + (∑ i, ∑ j, G i j * Vc i * Wpc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    rw [hLHS, hRHS]
    have hCV : (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j := by
      rw [sum4_swap_outer_inner (fun l j k i => G l j * (Γ k i l * uc k * Vc i) * Wc j)]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
    have hCW : (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j))
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sum3_swap_outer_inner (fun l k j => G i l * Vc i * (Γ k j l * uc k * Wc j))]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => ?_)))
      rw [hGsymm i l]; ring
    rw [hCV, hCW]
  rw [show (∑ l, ∑ j, chartGramOnE (I := I) g α l j u *
        chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) *
        chartCoord (E := E) j (W t))
      + (∑ i, ∑ l, chartGramOnE (I := I) g α i l u *
          chartCoord (E := E) i (V t) *
          chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I
                  := I) g α i j) u) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))) from hval]
  exact hbase

end DifferentialGeometry.Geometry.Riemannian.AlongCurve
