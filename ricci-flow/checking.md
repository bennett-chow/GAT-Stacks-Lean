[Ricci Flow](README.md)

# Reproducing a check

Use the toolchain and lock file of the cited project. The papers and individual results use different revisions. These commands describe how to build the cited modules. See the linked project for its verification records.

## DifferentialGeometry

For short-time existence, compactness, uniqueness and the surface results use [DifferentialGeometry 1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) with Lean 4.36.0.

```sh
git clone https://github.com/qinz1yang/differential-geometry.git
cd differential-geometry
git checkout --detach 260d78bde1734eea2c25ed8b015c254d680f481f
lake exe cache get
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Existence
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Hamilton
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Isometry
```

## Surfaces

In the [same checkout](#differentialgeometry), choose the module corresponding to the [surface result](surfaces/README.md).

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetricNormalization
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowMaximalTime
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyFlow
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceIsometryInvariantRoundMetric
```

The [library’s citation file](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/CITATION.cff) credits Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow. See the [library acknowledgments](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) for the underlying projects.

## Separate projects and versions

- [Hamilton’s three-manifold theorem](three-manifolds/README.md) uses the paper’s release of DifferentialGeometry with Lean 4.29.0.
- [Metric flows](../projects/BamlerCompactness/README.md#verify-locally) use Lean 4.35.0-rc3 and the versions of DifferentialGeometry and Mathlib in the project manifest.
