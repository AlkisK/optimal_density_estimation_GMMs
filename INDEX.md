# Lean source index

Start with `GMM.Full.iid_gaussian_mixtures` in `GMMIID.lean`. The separate theorem `GMM.Full.charged_time` has explicit work assumptions. See `COVERAGE.md` for the eight requested proofs. The counts below use named public theorems and lemmas in source. The axiom audit also inspects private and compiler-generated declarations.

| Module | Proof lines including definitions and comments | Named statements |
|---|---:|---:|
| GMM.lean | 10464 | 410 |
| GMMHeat.lean | 3772 | 149 |
| GMMReferences.lean | 3776 | 157 |
| GMMTaylor.lean | 1284 | 35 |
| GMMConcentration.lean | 2398 | 51 |
| GMMGaussian.lean | 1289 | 85 |
| GMMExtras.lean | 1307 | 66 |
| GMMNode.lean | 1384 | 48 |
| GMMGeometry.lean | 1690 | 84 |
| GMMWindow.lean | 956 | 35 |
| GMMHermite.lean | 1433 | 44 |
| GMMSearch.lean | 649 | 23 |
| GMMAdaptive.lean | 1004 | 36 |
| GMMMain.lean | 314 | 10 |
| GMMLabels.lean | 77 | 3 |
| GMMSymbols.lean | 1276 | 55 |
| GMMFullTree.lean | 824 | 44 |
| GMMFull.lean | 415 | 13 |
| GMMGuarantees.lean | 248 | 7 |
| GMMIID.lean | 297 | 2 |
| **Total** | **34857** | **1357** |

The numbers in parentheses are one-based line numbers within each file. Names are relative to the local namespace.

## GMM.lean

### Cost

**Theorems**  `log_lower` (99), `log_inflate` (107), `one_stage` (115), `two_stage` (136)

### Dimension

**Definitions and structures**  `degree` (191), `features` (192), `coordinates` (193)

**Theorems**  `coords_pos` (195), `coords_le` (203)

### Success

**Theorems**  `two_stage` (260), `accuracy` (290)

### Normalize

**Theorems**  `pointwise` (336), `l1_square` (349), `normalized_square` (364)

### Geometry

**Definitions and structures**  `penalty` (443), `axisCost` (445), `spectralH` (575), `meanError` (578), `covarianceError` (579)

**Theorems**  `penalty_bounds` (448), `penalty_nonneg` (471), `term_nonneg` (475), `outside_interval` (481), `local_term` (496), `neg_log_lower` (517), `neg_log_upper` (521), `local_geometry` (534), `spectral_geometry` (581), `resolvent_contracts` (605), `correction_small` (614)

### Window

**Definitions and structures**  `shrink` (657), `newMean` (658), `newVar` (659), `factor` (660), `gaussian` (662), `window` (664), `normal` (775), `weight` (776), `tiltMean` (777), `tiltVar` (778), `normSq` (779), `moment` (780), `undo` (858)

**Theorems**  `shrink_pos` (670), `shrink_le_one` (674), `variance_bounds` (679), `newMean_sq_le` (687), `second_moment_le` (693), `complete_square` (699), `density_one` (707), `factor_pos` (726), `factor_upper` (731), `factor_le_one` (742), `determinant_lower` (748), `factor_lower` (761), `density_identity` (788), `moment_bound` (797), `weight_bound` (801), `weight_damping` (813), `weight_lower` (823), `heavy_window` (836), `total_mass` (848), `undo_exact` (860), `check_true` (874), `undo_var_error` (897), `undo_mean_error` (912), `resolvent` (952), `inverse_stability` (960), `covariance_stability` (966), `mean_stability` (984)

### WindowScale

**Theorems**  `removal_tolerance` (1023), `removal_of_check` (1059), `recovery` (1098)

### Interpolation

**Definitions and structures**  `heat` (1170), `ladder` (1230), `blend` (1252), `Small` (1267), `factors` (1321), `W` (1401), `coeffNorm` (1409)

**Theorems**  `heat_sub` (1173), `heat_cmul` (1177), `heat_one` (1184), `heat_zero` (1191), `heat_xmul` (1203), `heat_stable` (1225), `heat_ladder` (1232), `heat_blend` (1255), `commonTime` (1344), `W_eq_heat` (1403), `coeffNorm_le` (1411), `factor_of_mem` (1420), `eval_label` (1430), `derivative_label` (1436), `cut_common_time` (1450)

### MixedTime

**Definitions and structures**  `rootsAt` (1583), `CollisionLaw` (1592), `Space` (1657), `Data` (1658), `system` (1661), `cellRoots` (1719), `CellLaw` (1730), `BoundaryGrid` (1836), `Mesh` (1969)

**Theorems**  `sweep` (1498), `heat_top` (1554), `W_ne_zero` (1575), `rootsAt_bound` (1585), `count_nodes` (1597), `degree_space` (1672), `system_bijective` (1702), `sum_fibers` (1712), `sum_cellRoots` (1723), `nonconstant_slice` (1738), `strip` (1750), `grid_count` (1849), `scaled_coeffNorm` (1900), `cut_of_grid` (1909), `norm_pos` (1982), `system_of_mesh` (1990), `cut_of_mesh` (2034)

### TwoNodes

**Definitions and structures**  `Quad` (2118), `poly` (2123), `slope` (2124), `second` (2125), `W` (2126), `coeffNorm` (2127), `gap` (2139), `rho` (2140), `centered` (2162), `interpolate` (2165), `Matches` (2168), `Binary` (2240)

**Theorems**  `heat_formula` (2129), `spatial_taylor` (2134), `gap_pos` (2142), `gap_ge` (2150), `second_node` (2171), `correct` (2176), `centered_rep` (2187), `unique` (2199), `system` (2210), `cut_bound` (2247), `cut` (2295)

### Transport

**Definitions and structures**  `cuts` (2346), `cdf` (2349), `quant` (2365), `nextCut` (2396), `gap` (2399), `crossing` (2458), `charge` (2461), `Node` (2581), `heat` (2585), `scale` (2590), `raw` (2612), `CutBound` (2619), `kappa` (2659), `ScaledCutBound` (2730), `stack` (2820)

**Theorems**  `cdf_mono` (2352), `quant_mem` (2368), `quant_mono` (2373), `quant_le_iff` (2383), `nextCut_mem` (2401), `lt_nextCut` (2405), `nextCut_le` (2411), `gap_sum` (2420), `charge_nonneg` (2464), `charge_integrable` (2470), `charge_integral` (2476), `quant_gap` (2485), `sum_pow_bound` (2522), `quant_pow_le` (2536), `quant_integrable` (2550), `quant_integral_le` (2565), `scale_injective` (2592), `heat_scale` (2597), `cdf_expansion` (2629), `cdf_error` (2645), `cut_bounds` (2661), `below_cut` (2670), `gap_separation` (2682), `CutBound.scaled` (2740), `one_gap_scaled` (2745), `one_gap` (2810), `transport_of_scaled_cut` (2825), `transport_of_cut` (2849), `simultaneous` (2861), `transport_4k` (2901), `coupled` (2927)

### GaussianMoments

**Definitions and structures**  `scalarLaw` (3097)

**Theorems**  `heat_recurrence` (3001), `gaussian_moment` (3088), `scalarLaw_integrable` (3101), `scalarLaw_moment` (3109), `transport_scalarLaws` (3127)

### HeatBasis

**Definitions and structures**  `PolynomialCut` (3231)

**Theorems**  `heat_monomial` (3166), `heat_basis` (3194), `coeff_vector` (3207), `cutBound_of_polynomial` (3243), `constant_time_vector` (3273), `constant_time_scaled` (3317), `transport_common_variance` (3343)

### MeshTransport

**Definitions and structures**  `UniformMesh` (3390)

**Theorems**  `polynomialCut_of_mesh` (3396), `cutBound_of_mesh` (3435), `transport_of_mesh` (3439)

### MeshLocal

**Definitions and structures**  `RegularTime` (3478), `TimeSelector` (3482), `SpatialPartition` (3488), `LocalHeat` (3591)

**Theorems**  `mesh_of_local` (3503), `uniformMesh_of_local` (3598), `cutBound_of_local` (3604)

### Scalar

**Theorems**  `heat_majorant` (3640), `exp_dominates` (3679), `tail` (3704), `feasible` (3739)

### SmallTransport

**Definitions and structures**  `before` (3983)

**Theorems**  `two_nodes` (3851), `transport_two_nodes` (3896), `exceptional_arithmetic` (3923), `exceptional_strict` (3950), `coupled_parameters` (3962), `quant_ordered` (3986), `common_interval` (4042)

### Lift

**Definitions and structures**  `Vec` (4092), `Mat` (4093), `nrm` (4095), `frob` (4096), `D` (4097), `row` (4100), `bil` (4101), `u` (4102), `Sym` (4105), `shift` (4106), `estimateK` (4136), `estimateM` (4142), `cov` (4145), `estimateS` (4146), `Queried` (4190), `gap` (4393), `kept` (4501)

**Theorems**  `shift_row` (4108), `bil_shift_left` (4112), `bil_swap` (4117), `u_shift` (4125), `estimateK_sym` (4150), `estimateS_sym` (4162), `exactK` (4168), `exactM` (4179), `exactS` (4185), `entry_error` (4196), `row_error` (4223), `mean_error` (4236), `nrm_upper` (4257), `coord_le` (4277), `frob_upper` (4283), `cov_error` (4290), `stability` (4329), `common_order` (4439), `retained_soundness` (4521), `retained_coverage` (4577)

### Crude

**Definitions and structures**  `PSD` (4652), `trace` (4653), `KOf` (4654), `directions` (4796)

**Theorems**  `cov_KOf` (4657), `KOf_sym` (4662), `diag_nonneg` (4679), `abs_entry_le_trace` (4682), `query_abs` (4704), `query_norm` (4720), `moment_cutoffs` (4741), `shift_swap` (4804), `queried_mem` (4810), `directions_card` (4821), `cell_bound` (4833), `crude_coverage` (4845)

### Tree

**Definitions and structures**  `votes` (4916), `pool` (4921), `prune` (4926), `Edge` (5043), `PrefixOf` (5065), `Search` (5085), `Valid` (5101), `Output` (5104), `Close` (5106), `Tracks` (5109), `Pass` (5112), `Local` (5117), `Charges` (5249), `Visible` (5306)

**Theorems**  `intersect_majorities` (4902), `prune_spec` (4930), `local_pruning` (4972), `edge_last` (5045), `Edge.extend` (5047), `edge_snoc` (5052), `split_paths` (5068), `valid_root` (5147), `Valid.pre` (5153), `Valid.extend` (5157), `Local.witness` (5164), `Local.width` (5192), `Local.level_width` (5217), `Local.output_width` (5232), `Local.output_sound` (5242), `Charges.count` (5257), `Charges.depth` (5287), `Charges.log_depth` (5298), `Local.preserve` (5309), `Local.coverage` (5337), `parameter_bounds` (5363)

### TreeCover

**Definitions and structures**  `ClosedUnder` (5421), `Together` (5426), `component` (5429), `components` (5433), `retained` (5562), `Runs` (5568), `frontier` (5644), `outputs` (5651), `depthCap` (5654), `references` (5656), `checked` (5751)

**Theorems**  `mem_component` (5437), `clustering` (5470), `Charges.terminal_depth` (5517), `Local.log_search` (5536), `Runs.toLocal` (5594), `Runs.mem_frontier` (5665), `Runs.mem_outputs` (5702), `Runs.references` (5718), `checked_length` (5759), `Runs.checked_spec` (5766)

### Slab

**Definitions and structures**  `copyAt` (5815)

**Theorems**  `volume_copy` (5871), `volume_of_slab` (5884), `paper_gap` (5941), `paper_halving` (5966), `far_coordinate` (5980), `central_image` (6014), `charges_of_bodies` (6073)

### Adaptive

**Definitions and structures**  `scales` (6134), `dyadic` (6169), `target` (6182), `Tagged` (6215), `greedy` (6220), `pool` (6294), `ordered` (6302), `run` (6321)

**Theorems**  `mem_scales` (6137), `locate_scale` (6149), `dyadic_exists` (6164), `dyadic_spec` (6171), `target_ge` (6184), `target_dyadic` (6190), `scale_error` (6194), `greedy_subset` (6226), `greedy_covers` (6238), `greedy_disjoint` (6255), `packing_bound` (6273), `mem_pool` (6298), `ordered_spec` (6306), `length_run` (6325), `exists_heavy` (6330), `adaptive_references` (6350)

### Schedule

**Definitions and structures**  `threshold` (6439), `cost` (6440), `rate` (6441), `batch` (6442), `precision` (6748), `SingleOK` (6750), `AdaptiveOK` (6755)

**Theorems**  `rate_sum` (6444), `squares_sum` (6452), `failure_union` (6479), `log_sq` (6504), `rate_eq` (6512), `batch_le` (6516), `precision_bound` (6539), `pilot_le` (6567), `samples` (6590), `prefactor` (6640), `exponent_slack` (6667), `base_slack` (6682), `batch_sufficient` (6698), `AdaptiveOK.select` (6763), `reduction` (6786)

### Fit

**Definitions and structures**  `V` (6877), `Mat` (6878), `sgn` (6882), `empirical` (6896), `labels` (6899), `BasisData` (6924), `start` (6930), `dual` (6932), `column` (6934), `Valid` (6936), `Done` (6940), `pivot` (6943), `violations` (6946), `run` (6950), `select` (7044), `score` (7111), `tv` (7114), `Concentrated` (7151)

**Theorems**  `abs_sgn` (6884), `mul_sgn` (6888), `empirical_dot` (6902), `empirical_max` (6908), `empirical_bounded` (6914), `start_valid` (6959), `pivot_valid` (6969), `det_pivot` (6987), `pivot_growth` (6993), `det_bound` (7000), `run_correct` (7019), `select_correct` (7047), `exists_fuel` (7060), `scan_cap` (7067), `expand` (7083), `expansion_bound` (7091), `tv_triangle` (7120), `test_tv` (7133), `measurable_test` (7144), `coord_le_one` (7157), `comparator_residual` (7165), `l1_difference` (7181), `pairwise_tv` (7195), `fit_tv` (7213), `fit_from_samples` (7238)

### PGD

**Theorems**  `one_step` (7292), `tuning` (7316), `averaged` (7326)

### Optimize

**Definitions and structures**  `H` (7404), `row` (7409), `residual` (7411), `active` (7425), `objective` (7428), `gradient` (7453), `feasible` (7480)

**Theorems**  `inner_dot` (7406), `residual_dot` (7414), `active_exists` (7419), `residual_le` (7431), `convex_objective` (7435), `gradient_bound` (7457), `subgradient` (7462), `feasible_convex` (7482), `feasible_unit` (7489), `optimal` (7499), `sample_coord` (7529), `empirical_norm` (7539), `selected_bound` (7560), `project_exists` (7581), `project_inner` (7591), `project_contract` (7603), `project_nonexpansive` (7618), `perturbed_projection` (7639)

### Composition

**Definitions and structures**  `tv` (7743), `mix` (7745)

**Theorems**  `heavy` (7678), `weighted_error` (7722), `mix_integrable` (7747), `mix_density` (7752), `mix_tv_le` (7764), `comparator_bound` (7787)

### Blocks

**Definitions and structures**  `Vec` (7826), `Block` (7827), `form` (7829), `trace` (7832), `feasible` (7834), `assign` (7838), `dot` (7842), `model` (7886), `correction` (7890)

**Theorems**  `gram_form` (7844), `feasible_assign` (7862), `model_assign` (7894), `model_density` (7911)

### BlockNorm

**Definitions and structures**  `frobSq` (7997), `frobenius` (7998), `score` (8053), `envelope` (8067), `feature` (8070)

**Theorems**  `diag_nonneg` (7972), `entry_sq` (7987), `frobSq_le_trace_sq` (8000), `unit_ball_sq` (8015), `unit_ball` (8018), `form_linear` (8021), `feasible_convex` (8027), `feasible_closed` (8042), `score_bound` (8057), `feature_form` (8073), `feature_trace` (8080), `feature_ball_sq` (8088), `score_envelope` (8100), `model_score` (8106)

### Symmetric

**Definitions and structures**  `Upper` (8142), `Coord` (8143), `mult` (8145), `numbering` (8201), `scaled` (8204), `compress` (8207), `upperIndex` (8245), `expand` (8248), `region` (8276), `center` (8328)

**Theorems**  `mult_pos` (8147), `sum_upper` (8151), `upper_card` (8174), `coord_card` (8195), `compress_dot` (8210), `compress_norm_sq` (8224), `compress_inner` (8230), `compress_norm` (8237), `compress_expand` (8251), `expand_compress` (8260), `compress_mem` (8278), `region_unit` (8283), `region_convex` (8290), `region_closed` (8301), `feature_symm` (8309), `feature_norm` (8315), `model_dot` (8321), `center_form` (8331), `center_feasible` (8338), `region_nonempty` (8351), `envelope_density` (8356)

### Reduction

**Theorems**  `score_barycenter` (8409), `comparator_from_scales` (8419), `accuracy_on_empirical_event` (8457)

### Pipeline

**Definitions and structures**  `Trial` (8521), `Conditions` (8534), `loss` (8561)

**Theorems**  `probability_reduction` (8567), `cost_reduction` (8605)

### StageCost

**Definitions and structures**  `singleWork` (8763)

**Theorems**  `log_pow_linear` (8656), `log_ratio` (8672), `search_le` (8694), `pairs_le` (8722), `pool_size` (8748), `scan_le` (8769), `factor_le` (8788), `stage_resources` (8803), `cost_from_thresholds` (8877)

### TreeCost

**Definitions and structures**  `ratio` (8927), `depth` (8928), `nodes` (8929), `pilots` (8930), `factor` (8931), `nodeWork` (9088)

**Theorems**  `factor_one` (8933), `ceil_log` (8938), `log_ratio` (8950), `nodes_le` (8971), `pilots_le` (8991), `total_pilots` (9011), `nodes_base` (9039), `failure` (9057), `node_factor` (9091), `total_work` (9113), `at_scale` (9151)

### TreeEvent

**Definitions and structures**  `Call` (9192), `initial` (9198), `minimum` (9199), `output` (9201), `Valid` (9204), `Good` (9209), `Events` (9226)

**Theorems**  `length_output` (9214), `valid_output` (9218), `failure_bound` (9232)

### FitCost

**Definitions and structures**  `samples` (9282), `steps` (9283), `scans` (9284), `work` (9330)

**Theorems**  `scans_sufficient` (9286), `samples_sufficient` (9298), `steps_sufficient` (9301), `log_cubic` (9304), `scans_le` (9316), `rounded_le` (9334), `counts` (9348), `totals` (9382), `cost_from_calls` (9430), `dimensions` (9485)

### Hermite

**Definitions and structures**  `generated` (9600)

**Theorems**  `tail` (9541), `truncation` (9564), `generated_of_norm` (9625), `generated_bound` (9650)

### Approx

**Definitions and structures**  `Density` (9696), `Expansion` (9716), `Family` (9758)

**Theorems**  `Density.tv_le_one` (9701), `correction_of_expansion` (9728), `Family.comparator` (9769)

### ProjectFit

**Definitions and structures**  `Projector` (9808), `iterate` (9820), `estimate` (9826), `fitted` (9856), `Fresh` (9860)

**Theorems**  `projector_exists` (9812), `estimate_correct` (9831), `fit_on_success` (9872)

### Concentration

**Definitions and structures**  `Expected` (9929)

**Theorems**  `rate_small` (9942), `failure` (9959), `sampling_failure` (9968), `uniform` (9977), `uniform_with_cap` (9995)

### Main

**Definitions and structures**  `refs` (10040), `success` (10043), `FitInputs` (10050)

**Theorems**  `FitInputs.fresh` (10059), `main_reduction` (10082)

### RankOne

**Theorems**  `rank_one_score` (10182)

### PSDTrial

**Definitions and structures**  `coordinatesOf` (10224), `SpectralData` (10249), `System` (10276), `PSDInputs` (10325)

**Theorems**  `normalized_rank_one` (10230), `spectral_expansion` (10263), `System.density` (10291), `System.bound` (10306), `System.projector` (10316), `PSDInputs.reduce` (10338)

### TreeMain

**Theorems**  `tree_reduction` (10386)


## GMMHeat.lean

### Branch

**Definitions and structures**  `Ordered` (33), `trim` (36), `Path` (99), `step` (148), `speed` (149), `variation` (150)

**Theorems**  `trim_mono` (38), `trim_subset` (45), `interior` (50), `trim_bound` (73), `Path.jet` (112), `parameters` (152), `Path.midpoint` (160), `move_jet` (204), `eval_zero_derivative` (231), `heat_value` (239)

### HeatFlow

**Definitions and structures**  `Wlin` (304)

**Theorems**  `W_zero` (274), `W_apply_zero` (279), `W_one` (281), `W_sub` (283), `W_add` (287), `W_cmul` (292), `W_smul` (297), `W_C` (300), `W_xmul` (309), `derivative_W` (317), `iter_derivative_W` (325), `induction_flow` (333), `W_comp` (354), `W_inv` (364), `W_cancel` (367), `along_deriv` (371), `time_deriv` (393)

### BranchHeat

**Definitions and structures**  `jet` (437), `rate` (440), `Critical` (452)

**Theorems**  `recover` (421), `jet_deriv` (443), `Critical.path` (462), `Critical.bound` (477), `overhead` (496), `margin` (515), `no_small_branch` (546)

### Vertical

**Definitions and structures**  `prodP` (585), `weight` (586)

**Theorems**  `prodP_factor` (589), `prodP_degree` (593), `prodP_ne` (601), `unique` (610), `representation` (618), `sparse_grid` (638), `iter_factor` (683), `far` (694), `far_bound` (731), `at_max` (766), `good_point` (820), `stable` (855), `clear_line` (884)

### Selector

**Definitions and structures**  `Decomposition` (954), `Oscillation` (961)

**Theorems**  `long_gap` (911), `timeSelector_of_osc` (965), `oscillation` (990), `timeSelector` (1030)

### SignTests

**Definitions and structures**  `ZeroTest` (1053), `Smooth` (1118), `second` (1125), `accelNum` (1131), `jetNum` (1132), `test` (1171), `SignTests` (1219)

**Theorems**  `ZeroTest.propagate` (1062), `ZeroTest.pull` (1075), `ZeroTest.ordered` (1089), `Smooth.rate_deriv` (1138), `Smooth.numerators` (1146), `Smooth.critical` (1191), `SignTests.decomposition` (1230)

### JetBox

**Definitions and structures**  `Bideg` (1268), `flow` (1327), `atPair` (1366)

**Theorems**  `mono` (1274), `add` (1277), `neg` (1282), `sub` (1285), `mul` (1289), `pow` (1295), `const` (1306), `real` (1313), `variableX` (1315), `sums` (1320), `flow_spec` (1331), `iterdeg` (1344), `flow_deg` (1351), `flow_degree` (1361), `atPair_C` (1369), `atPair_X` (1374), `atPair_jet` (1378)

### TestPoly

**Definitions and structures**  `accP` (1393), `numP` (1395), `testPoly` (1399)

**Theorems**  `testPoly_bound` (1424), `testPoly_spec` (1439), `Smooth.test_cont` (1446)

### Resultant

**Definitions and structures**  `eval2` (1476)

**Theorems**  `resultant_bound` (1541)

### Eliminate

**Definitions and structures**  `Transition` (1615), `LevelCount` (1647)

**Theorems**  `transition_bound` (1653), `transition_cover` (1678), `zero_local` (1698), `eliminate` (1725)

### TestCert

**Theorems**  `test_cert` (1769)

### Implicit

**Theorems**  `spatial_factor` (1819), `implicit_heat` (1855), `smooth_of_continuous` (1873)

### Count

**Definitions and structures**  `crossing` (1923)

**Theorems**  `mem_crossing` (1926), `crossing_le` (1933), `crossing_step` (1936), `charge` (1951)

### Odd

**Definitions and structures**  `tally` (2074), `changes` (2079)

**Theorems**  `opposite_near` (2004), `odd_local_family` (2049), `odd_local` (2068), `lower_cell` (2112)

### Upper

**Theorems**  `heat_continuous` (2161), `distinct_le_order` (2177), `upper_family` (2218), `upper_local` (2247)

### NoEscape

**Definitions and structures**  `Trapped` (2269)

**Theorems**  `trapped_fixed` (2282), `trapped_heat` (2301), `trapped_level` (2328)

### TwistedRolle

**Theorems**  `twisted_rolle` (2413)

### HeatPositive

**Theorems**  `one_sign_of_even` (2462), `polynomial_gaussian` (2506), `no_roots_of_even` (2529)

### Collision

**Definitions and structures**  `collisionTimes` (2621)

**Theorems**  `variation` (2571), `between` (2601), `monotone_count` (2606), `collision` (2613), `strict_drop` (2624), `finitely_many` (2631), `nonsingular` (2643)

### Cells

**Definitions and structures**  `mass` (2667)

**Theorems**  `tally_total` (2671), `changes_total` (2677), `mass_total` (2683), `away` (2701), `upper_cell` (2717)

### Locallaw

**Definitions and structures**  `Clear` (2776)

**Theorems**  `Clear.compl` (2779), `local_counts` (2783), `near_event` (2795), `cell_charge` (2811), `propagate` (2856), `local_monotone` (2883), `interval_collision` (2892), `cell_law` (2913)

### RootLoss

**Theorems**  `card_times` (2952), `isolating` (2969), `exact_loss` (3022)

### ContinuousBranch

**Theorems**  `constant_count` (3116), `continuous_branch` (3173)

### SmoothCut

**Theorems**  `smooth_cut` (3221)

### FinalHeat

**Theorems**  `sign_tests` (3252)

### VerticalQuant

**Theorems**  `vertical` (3291)

### CutCells

**Theorems**  `stable_membership` (3337), `cut_cells` (3353), `partition` (3401)

### Levels

**Theorems**  `regular_counts` (3444), `level_continuous` (3472), `transfer` (3484)

### Spatial

**Theorems**  `degree_positive` (3534), `spatial` (3558)

### Quantitative

**Theorems**  `localHeat_explicit` (3662)

### GeneralTransport

**Theorems**  `MixedTime.regular_time` (3703), `mesh_general` (3713), `cut_general` (3717), `cut_4k` (3722), `quantiles_by_moments` (3731), `MixedTime.interpolate` (3745)


## GMMReferences.lean

### Direction

**Definitions and structures**  `slope` (48), `quad` (52), `slide` (55), `cube` (206), `factor` (216), `center` (218), `copy` (246), `small` (367), `SameOrder` (423), `uniformCube` (461)

**Theorems**  `slide_slope` (59), `slide_gap` (65), `direction` (111), `separated` (162), `mem_cube` (209), `small_ball` (378), `pair_order` (406), `cube_order` (430), `cube_pos` (464), `probability_cube` (476), `uniform_order` (483)

### QuantileBridge

**Definitions and structures**  `lower` (529), `upper` (532), `base` (628), `clip` (630), `truth` (633), `Grid` (637), `Cells` (677)

**Theorems**  `endpoints` (534), `pick` (555), `transfer` (591), `transfer_all` (642), `select_all` (652), `padding` (659), `sound_cells` (699), `cover_cells` (731)

### CrudeCells

**Definitions and structures**  `points` (802), `cell` (806)

**Theorems**  `cell_exists` (809), `cell_constant` (816), `points_card` (834), `cells_from_cuts` (856)

### ProjectionFit

**Definitions and structures**  `proj` (887), `moments` (890), `atom` (914), `lawCuts` (986), `lawCDF` (989), `partition` (992), `sample` (995), `tuple` (1112), `listing` (1115), `Represents` (1123)

**Theorems**  `projected_value` (893), `atom_nonneg` (917), `sum_atom` (924), `stack_atom` (932), `grid_proj` (1002), `sample_proj` (1015), `partition_card` (1021), `count_dirs` (1036), `cells_of_moments` (1043), `listing_card` (1129), `reconstruct` (1155)

### CrudeList

**Definitions and structures**  `ScalarFit` (1266), `Constraints` (1270), `solver` (1276), `Accurate` (1280), `budget` (1353), `readout` (1365), `fit` (1368), `crude` (1371)

**Theorems**  `mem_queried` (1205), `projected_mean` (1220), `projected_var` (1227), `solve_scalar` (1285), `scalar_accuracy` (1340), `only_queries` (1375), `crude_card` (1388), `crude_on_order` (1392)

### Bisection

**Definitions and structures**  `Box` (1443), `Inside` (1450), `Feasible` (1452), `Valid` (1454), `width` (1456), `mid` (1458), `low` (1460), `high` (1463), `step` (1466), `sweep` (1507), `refineBox` (1531)

**Theorems**  `step_ok` (1469), `step_le` (1491), `step_width` (1502), `sweep_ok` (1511), `refine_ok` (1535), `approximation` (1550)

### MomentMesh

**Definitions and structures**  `Close` (1578), `coeff` (1635), `rounds` (1701)

**Theorems**  `Close.mul` (1583), `Close.pow` (1603), `Close.mono` (1612), `Close.half` (1617), `coeff_close` (1637), `Close.sum` (1649), `heat_close` (1666), `mixture` (1682), `rounds_spec` (1703), `mesh_small` (1717)

### ScalarSearch

**Definitions and structures**  `Axes` (1755), `encode` (1757), `decode` (1760), `amax` (1767), `vmax` (1768), `domain` (1770), `problem` (1774), `search` (1834), `Successful` (1837)

**Theorems**  `decode_encode` (1763), `domain_ok` (1777), `coordinate_close` (1811), `search_ok` (1845), `query_count` (1885), `finite_solver` (1899), `oracle_exists` (1924)

### RandomList

**Theorems**  `randomized_list` (1950)

### OracleList

**Definitions and structures**  `bisectFit` (1997), `bisectList` (2001)

**Theorems**  `bisect_queries` (2006), `bisect_on_order` (2019), `oracle_randomized_list` (2075)

### Frame

**Definitions and structures**  `column` (2127), `install` (2129), `Spans` (2170), `best` (2176), `grow` (2190), `Valid` (2226), `frozen` (2234), `failures` (2279), `improve` (2282), `budget` (2328), `chooseBasis` (2333), `transform` (2384), `energy` (2438), `form` (2440), `gram` (2468), `sampleGram` (2471), `augmented` (2567), `location` (2569), `affineRow` (2571)

**Theorems**  `installed` (2131), `kept` (2136), `det_install` (2141), `dual_column` (2148), `dual_install` (2153), `best_max` (2180), `best_nonzero` (2185), `grow_succ` (2199), `grow_det` (2205), `grow_fixed` (2214), `grow_valid` (2228), `frozen_apply` (2236), `frozen_tri` (2240), `frozen_bound` (2245), `frozen_det` (2254), `det_ratio` (2263), `install_valid` (2290), `improve_correct` (2299), `budget_gt` (2330), `basis_spec` (2335), `scan_budget` (2348), `centered_spans` (2361), `invertible` (2386), `frame` (2404), `quadratic_bound` (2442), `square_dot` (2474), `gram_action` (2479), `sample_action` (2491), `fourth_tail` (2499), `uniform_transfer` (2528), `affineRow_apply` (2574), `energy_pos` (2585), `affineRow_ne_zero` (2593), `affine_span_of_matrix` (2607), `pilot_geometry` (2632), `small_body` (2702), `retained_bodies` (2725), `volume_failure` (2748), `gauss_tail_arithmetic` (2766), `samples_lower` (2803), `pilot_exp` (2817), `count_laplace` (2856), `label_failure` (2872), `entry_failure` (2917), `failure_sum` (2970), `entry_scale` (3024), `matrix_event` (3039), `block_success` (3091)

### PilotGaussian

**Definitions and structures**  `direction` (3164), `score` (3166), `cropped` (3223), `omitted` (3225), `Good` (3295), `productPDF` (3329), `batch` (3439), `hits` (3459), `frequent` (3462), `Supports` (3534), `body` (3576), `InBodies` (3615), `observation` (3673), `central` (3696), `factorOf` (3733)

**Theorems**  `score_eq` (3168), `score_measurable` (3173), `energy_eq` (3177), `score_law` (3182), `score_integrable` (3194), `score_moment` (3203), `score_second` (3211), `score_fourth` (3217), `cropped_measurable` (3227), `cropped_bound` (3237), `cropped_pair` (3247), `omitted_int` (3255), `omitted_small` (3263), `gaussian_block` (3303), `productPDF_nonneg` (3331), `productPDF_int` (3334), `productPDF_one` (3340), `pi_density` (3346), `gaussian_integral` (3360), `density_one_le` (3368), `gaussian_le_volume` (3376), `density_ratio` (3388), `product_ratio` (3397), `gaussian_tail` (3405), `pilot_tail` (3428), `batch_law` (3447), `batch_independent` (3454), `one_count` (3465), `label_batch` (3499), `supports_label` (3540), `supports_all` (3558), `body_compact` (3579), `one_body` (3594), `body_batch` (3621), `combine_batches` (3644), `retained_list` (3679), `pilot_concentration` (3703), `factorOf_det` (3735), `latent_law` (3742), `Good.gaussian_moment` (3749)


## GMMTaylor.lean

### HermiteBasis

**Definitions and structures**  `probPoly` (21), `basis1` (48), `standard` (65), `tensor` (68), `Whitens` (98), `features` (125)

**Theorems**  `recurrence` (23), `duality` (35), `gaussian_pair` (42), `basis1_orthonormal` (50), `tensor_continuous` (70), `tensor_orthonormal` (76), `Whitens.pair` (105), `system` (130)

### LogRatio

**Definitions and structures**  `logRoot` (156)

**Theorems**  `logRoot_bound` (215)

### TaylorMoments

**Definitions and structures**  `majorant` (295)

**Theorems**  `standard_even` (263), `axis_moment` (279), `majorant_bound` (297), `majorant_moment` (318)

### ExpApprox

**Definitions and structures**  `partialExp` (346)

**Theorems**  `slope_exp` (348), `remainder` (383), `weighted` (406)

### TaylorError

**Definitions and structures**  `rootModel` (470), `approximant` (471)

**Theorems**  `log_moment` (434), `partialExp_continuous` (474), `l2_error` (478)

### HermiteIndex

**Definitions and structures**  `dropSlack` (543), `enumerate` (571), `index` (578)

**Theorems**  `index_injective` (580), `index_range` (583), `index_constant` (593)

### HermiteExpand

**Definitions and structures**  `vector` (614), `monicProduct` (647)

**Theorems**  `Whitens.parseval` (617), `represent_linear` (834), `represent` (846)

### TaylorPSD

**Definitions and structures**  `basis` (866), `Aligned` (871)

**Theorems**  `Aligned.exact` (878), `approximate_rank_one` (886)

### Direct

**Definitions and structures**  `DirectFamily` (949)

**Theorems**  `DirectFamily.comparator` (959), `fit_direct` (976), `main_direct` (1001)

### TaylorSetup

**Definitions and structures**  `scale` (1100), `Inputs` (1138)

**Theorems**  `scale_pos` (1102), `fits` (1106), `reference` (1124), `Inputs.reduce` (1154)

### TaylorTree

**Theorems**  `tree_taylor` (1207)


## GMMConcentration.lean

### Empirical

**Definitions and structures**  `empirical` (23)

**Theorems**  `empirical_probability` (26), `integral_empirical` (32), `empirical_real` (40)

### LayerFit

**Definitions and structures**  `HalfspaceBound` (147)

**Theorems**  `HalfspaceBound.signed` (156), `HalfspaceBound.sign` (173)

### VC

**Definitions and structures**  `Rademacher` (208)

### Symmetrization

**Theorems**  `symmetrization_trace` (386), `symmetrization` (463)

### VCGrowth

**Definitions and structures**  `patterns` (487), `thresholds` (496), `PairClass` (499)

**Theorems**  `mem_patterns` (491), `patterns_pair_le` (502), `vc_thresholds` (539), `patterns_thresholds` (571), `patterns_pair` (587)

### VCTrace

**Definitions and structures**  `densePairs` (605)

**Theorems**  `pair_class_densePairs` (609), `measurable_pair` (654), `pair_discrepancy_lip` (664), `pair_discrepancy` (689)

### Entropy

**Definitions and structures**  `mismatch` (713), `Entropy` (718)

### RademacherSum

**Definitions and structures**  `signed` (734)

**Theorems**  `signed_envelope` (766)

### Chaining

**Theorems**  `Entropy.rademacher` (907)

### VCInverse

**Theorems**  `patterns_inverse` (1050)

### VCProjection

**Theorems**  `net` (1231)

### MeanVC

**Theorems**  `mean_pair` (1256)

### ExpectedIID

**Definitions and structures**  `target` (1336), `sampleLaw` (1422)

**Theorems**  `sample_discrepancy` (1310), `target_probability` (1339), `integral_target` (1350), `expected_marginals` (1380), `expected_iid` (1428)

### WindowFeatures

**Definitions and structures**  `Point` (1454), `Aug` (1455), `Feature` (1456), `Coordinates` (1457), `aug` (1459), `lift` (1463), `affine` (1477), `energy` (1484), `score` (1487)

**Theorems**  `lift_one` (1465), `measurable_lift` (1467), `card_feature` (1474), `affine_eq` (1480), `energy_lift` (1509), `score_lift` (1516), `measurable_energy` (1523), `measurable_score` (1528), `lift_pair` (1533)

### WindowSample

**Theorems**  `window_sample` (1571)

### Slice

**Definitions and structures**  `slice` (1647)

**Theorems**  `bounded_slice` (1628), `weighted_slice` (1702)

### WindowBound

**Theorems**  `energy_nonneg` (1760), `inside_power` (1792)

### MomentTransfer

**Definitions and structures**  `windowed` (1836), `PairBound` (1843)

**Theorems**  `measurable_windowed` (1839), `moment_transfer` (1917)

### Deviation

**Theorems**  `difference_mgf` (2028), `bounded_difference` (2090)

### TailVC

**Theorems**  `tail_pair` (2119)

### UniformMoments

**Theorems**  `uniform_moments` (2179)

### BatchEvent

**Definitions and structures**  `Accurate` (2220)

**Theorems**  `bad_batch` (2226)

### VCDimension

**Theorems**  `vc_pair` (2258)

### VCOracle

**Definitions and structures**  `observed` (2319), `Projected` (2323), `WindowModel` (2342)

**Theorems**  `Accurate.direction` (2328), `empirical_randomized_list` (2353), `empirical_oracle_list` (2374)


## GMMGaussian.lean

### GaussianAffinity

**Definitions and structures**  `axis` (21), `midMean` (53), `midVar` (54), `pdf` (78), `standard` (93), `hellinger` (124), `law` (150), `diagonal` (166), `coords` (196), `induced` (198), `residual` (266)

**Theorems**  `axis_pos` (23), `axis_int` (26), `axis_one` (29), `log_axis` (33), `axis_ratio` (41), `midVar_pos` (56), `axis_affinity` (60), `pdf_pos` (80), `pdf_int` (83), `pdf_one` (87), `standard_pos` (95), `log_ratio` (97), `affinity_density` (107), `affinity` (118), `hellinger_eq` (127), `law_pdf` (152), `axis_map` (168), `diagonal_law` (181), `coords_measurable` (200), `pdf_measurable` (203), `induced_measurable` (207), `coords_volume` (211), `induced_integral` (218), `induced_hellinger` (226), `induced_hellinger_eq` (240), `induced_log_ratio` (245), `induced_map` (254), `residual_measurable` (268), `diagonal_measurable` (272), `residual_map` (276), `diagonal_residual` (285)

### GaussianAligned

**Theorems**  `induced_density` (304), `standard_law` (313), `reference_whitens` (317), `component_whitens` (322), `aligned` (333), `standard_formula` (344), `ortho_det` (351), `rotate_standard` (356), `rotated` (364), `rotated_aligned` (371), `centered_axis` (386), `reparametrize` (397), `induced_comp` (408), `svd_from_gram` (414), `singular_axes` (435), `pair_aligned` (464)

### GaussianMetric

**Definitions and structures**  `Component` (496), `density` (504), `whitening` (505), `root` (516), `rootLp` (523)

**Theorems**  `isDensity` (507), `measurable` (510), `whitens` (513), `root_mem` (518), `dist_eq` (527), `aligned` (545), `strictly_positive` (551)

### GaussianModel

**Definitions and structures**  `ofFactor` (566), `ofCovariance` (596)

**Theorems**  `law_ofFactor` (571), `factor_pushforward` (585), `ofCovariance_law` (601)

### IIDModel

**Definitions and structures**  `Sampled` (623)

**Theorems**  `Sampled.inputs` (643)

### NodeTrials

**Definitions and structures**  `NodeTrials` (677)

**Theorems**  `NodeTrials.events` (685)

### SampledTree

**Theorems**  `sampled_tree` (726)

### Envelope

**Definitions and structures**  `sampling` (798), `under` (802), `ratio` (805)

**Theorems**  `sampling_valid` (816), `ratio_measurable` (860), `under_ratio` (864), `ratio_density` (872), `ratio_whitens` (884), `Aligned.ratio` (890), `under_probability` (900), `from_ratio` (908), `tv_under` (919), `mix_ratio` (933), `normalized_sampling` (939), `measurable_score` (948), `assemble_sampled` (961)

### GaussianInputs

**Definitions and structures**  `mixtureLaw` (1024), `envelopePDF` (1027)

**Theorems**  `mixtureLaw_probability` (1031), `envelope_valid` (1038), `recover` (1049), `sampled` (1067)

### DensityLearner

**Definitions and structures**  `fill` (1109), `chosen` (1117), `size` (1120), `enum` (1126), `radius` (1129), `project` (1158), `env` (1169), `featureMap` (1171), `fit` (1177), `trial` (1185)

**Theorems**  `fill_covers` (1112), `size_eq` (1122), `radii` (1131), `has_projection` (1141), `nearest_exists` (1150), `project_spec` (1161), `trial_sampled` (1199)

### MainGaussian

**Theorems**  `gaussian_tree` (1232)


## GMMExtras.lean

### SharedBatch

**Theorems**  `shared_batch_list` (25)

### VCMajority

**Definitions and structures**  `repetitions` (60)

**Theorems**  `majority` (104)

### VCBoost

**Theorems**  `boosted_oracle_list` (166)

### BisectCost

**Definitions and structures**  `queries` (205), `history` (228)

**Theorems**  `queries_length` (209), `replay_sweep` (215), `history_length` (232), `replay` (238), `search_queries` (252)

### PolyOracle

**Definitions and structures**  `Poly` (281), `Pt` (282), `Expr` (286), `System` (345)

**Theorems**  `const` (289), `coord` (292), `Expr.mono` (295), `Expr.mul` (299), `Expr.add` (304), `Expr.sub` (309), `finite` (313), `variable_one` (322), `heat_term` (325), `moment` (338), `System.mono` (349), `System.and` (353), `forall_system` (368), `ineq` (386), `absolute` (391), `variable_degree` (394), `inside_polys` (397), `moment_polys` (406), `constraint_polys` (422), `polynomial_query` (442), `solver_of_polynomial_decisions` (454)

### ProjectionLaw

**Definitions and structures**  `projection` (482), `components` (489), `Parameters` (494)

**Theorems**  `projection_apply` (485), `projection_gaussian` (501), `projection_integrable` (514), `projection_moments` (523)

### ProjectionLink

**Theorems**  `affine_measurable` (556), `projected_of_window` (566), `projected_mass` (587), `model_of_window` (603)

### MatrixWindow

**Definitions and structures**  `matrixDensity` (632), `contraction` (636)

**Theorems**  `contraction_spec` (661), `complete_matrix` (687), `matrix_identity` (715)

### WindowMass

**Theorems**  `contraction_bounds` (776), `contraction_det` (801), `matrix_mass` (821), `matrix_heavy` (849)

### WindowProjection

**Definitions and structures**  `newMean` (892), `newCov` (895), `newMass` (898)

**Theorems**  `newCov_sym` (905), `newCov_bound` (911), `newMass_bound` (916), `model_of_matrix` (925)

### WindowWeighted

**Definitions and structures**  `matrixLaw` (957), `factor` (960)

**Theorems**  `factor_meas` (963), `matrix_meas` (967), `push_window` (972), `weight_one` (985), `weighted_pushforward` (1004), `model_from_affine_density` (1024)

### DualCache

**Definitions and structures**  `Cache` (1051), `init` (1056), `Good` (1059), `replace` (1082), `bad` (1119), `loop` (1122), `selectCached` (1153)

**Theorems**  `good_init` (1062), `Good.dual` (1073), `Good.replace` (1088), `loop_eq` (1130), `selectCached_eq` (1156)

### ScanOps

**Definitions and structures**  `Charged` (1179), `dot` (1185), `test` (1187), `mean` (1191), `array` (1194), `feature` (1197), `label` (1202), `scan` (1205), `update` (1212), `execute` (1220), `featureOps` (1244), `scanOps` (1245), `pivotOps` (1246), `solve` (1271)

**Theorems**  `execute_eq` (1230), `scan_ops` (1249), `update_ops` (1253), `execute_ops` (1257), `solve_spec` (1277), `per_scan_le` (1285), `solve_budget` (1294)


## GMMNode.lean

### ContProj

**Theorems**  `continuous_best` (18), `continuous_projector_exists` (30)

### CoeffSpace

**Definitions and structures**  `coefficients` (49)

**Theorems**  `coefficients_measurable` (55), `measurable_refs` (58), `project_continuous` (75)

### KernelSample

**Theorems**  `kernel_batch` (97), `kernel_sample` (128)

### SelectMeas

**Theorems**  `measurable_empirical` (169), `measurable_labels` (179), `measurable_dual` (197), `measurable_pivot` (213), `measurable_select` (303)

### IterateMeas

**Theorems**  `measurable_active` (324), `measurable_gradient` (350), `measurable_iterate` (378), `measurable_mean_iterate` (392)

### FeatureMeas

**Theorems**  `component_measurable` (423), `feature_measurable` (445)

### JointEstimator

**Definitions and structures**  `sampler` (520), `evaluate` (532)

**Theorems**  `estimate_measurable` (477), `joint_features` (486), `fit_measurable` (494), `has_sampler` (513), `sampler_measurable` (522), `sampler_law` (526), `evaluate_measurable` (536)

### MeasOrder

**Definitions and structures**  `TagFn` (554), `evalTags` (556)

**Theorems**  `ordered_eval` (563)

### MeasDist

**Theorems**  `measurable_density_at` (588), `dist_measurable` (597)

### MeasGreedy

**Theorems**  `measurable_after_greedy` (636), `measurable_greedy` (671)

### MeasLists

**Theorems**  `measurable_chosen` (747)

### OutputLaw

**Definitions and structures**  `fitRatio` (794), `returned` (842)

**Theorems**  `ratio_normalized` (800), `fit_density` (836), `event_eq` (847), `measurable_loss` (863)

### PairBatch

**Theorems**  `paired` (888)

### PilotLaw

**Theorems**  `factor_exists` (945), `location_law` (957), `draw_law` (967), `pilot_law_ofFactor` (1004), `pilot_law` (1017)

### ConditionalNode

**Definitions and structures**  `Stage` (1049), `PilotDraw` (1078), `PilotOK` (1081), `PilotStage` (1088), `WindowState` (1118), `ListOK` (1125), `ListStage` (1133), `FreshNodeTrials` (1158)

**Theorems**  `Stage.bound` (1056), `PilotStage.observations` (1098), `PilotStage.bound` (1107), `ListStage.bound` (1140), `FreshNodeTrials.nodeTrials` (1168)

### FreshTree

**Theorems**  `fresh_tree` (1203)

### MeasurableTree

**Definitions and structures**  `treeLists` (1296), `pilotBudget` (1300), `fitLaw` (1305), `fromLists` (1309)

**Theorems**  `measurable_tree` (1317)


## GMMGeometry.lean

### ParamDist

**Definitions and structures**  `Param` (15), `aff` (21), `paramMetric` (35)

**Theorems**  `nrm_euclidean` (24), `dist_param` (56)

### Pull

**Definitions and structures**  `pull` (70)

### Chart

**Definitions and structures**  `Chart` (86), `unitChart` (91), `Chart.A` (93), `Chart.b` (94), `Chart.act` (95), `Chart.coord` (105), `Chart.target` (115), `keep` (131), `retained` (133), `BasisReady` (146), `basisChart` (149), `chart` (153)

**Theorems**  `Chart.invertible` (97), `Chart.apply` (101), `Chart.affine` (110), `Chart.pd` (118), `retained_range` (136), `chart_eq` (156), `chart_anchors` (160), `ready_of_good` (171)

### CentralRegion

**Definitions and structures**  `child` (188)

**Theorems**  `transform_eq_affine` (191), `transform_location` (195), `cov_trace` (203), `pilot_energy` (209), `Good.energy_bound` (223), `variance_error` (237), `cov_direction` (255), `central_child` (325)

### ParamTransfer

**Definitions and structures**  `atFrame` (447), `reframe` (450)

**Theorems**  `aff_lipschitz` (421), `reframe_exact` (460), `reframe_lipschitz` (474), `frame_lipschitz` (488)

### Flow

**Definitions and structures**  `Cluster` (512), `Path` (513), `pick` (516), `Small` (523), `axis` (526), `Stop` (529), `terminal` (531), `restrictRegion` (539), `Data` (544), `backRegion` (551), `region` (557), `current` (558), `ready` (559), `transfer` (588), `emitAt` (605), `emit` (610)

**Theorems**  `pick_mem` (519), `terminal_snoc` (536), `region_snoc` (561), `region_nested` (568), `region_prefix` (573), `inherited` (580), `transfer_bound` (591), `emit_snoc` (615)

### TerminalNorm

**Theorems**  `whiten_dot` (647), `whiten_frob` (684), `whiten_mean` (694)

### TerminalAxes

**Theorems**  `factor_axes` (764)

### Terminal

**Theorems**  `terminal_factor` (841), `factor_gram` (859), `terminal` (867), `density_pull` (876), `dist_pull` (882), `pull_factor` (887), `terminal_pull` (899)

### ChartTransfer

**Theorems**  `Chart.target_eq` (924), `Chart.target_reframe` (930), `chart_transfer` (936)

### BodyCharge

**Definitions and structures**  `WitnessedCut` (1121)

**Theorems**  `body_initial` (965), `body_mono` (982), `body_volume_mono` (986), `body_convex` (1006), `child_geometry` (1022), `body_charge` (1090), `charges_of_pilots` (1140), `depth_of_charges` (1164)

### Decision

**Theorems**  `axis_spec` (1191), `Stop.positive` (1220), `stop_accurate` (1225), `region_closed_convex` (1236), `energy_from_pilot` (1244), `keep_central` (1253)

### Unwindow

**Definitions and structures**  `Raw` (1280), `M` (1281), `left` (1285), `Lower` (1288), `passes` (1291), `restore` (1294), `recovered` (1299), `Correct` (1303), `Entries` (1354)

**Theorems**  `recovered_card` (1309), `sq_dot` (1314), `diag_le` (1318), `Lower.unit` (1324), `Lower.entry` (1336), `Entries.mul` (1356), `Entries.vec` (1367), `Entries.quad` (1377), `Entries.scaled` (1390), `Entries.passes` (1397), `Lower.perturb` (1403), `coordinates` (1412), `inverse_gap` (1436), `inverse_entries` (1444), `undo_product` (1454), `true_inverse` (1461), `nrm_upper_d` (1472), `frob_upper_d` (1475), `restored_distance` (1499), `restore_close` (1536), `near_passes` (1575), `heavy_window` (1599), `local_list` (1622), `restored_hermitian` (1652), `recovered_symm` (1665), `bisect_symm` (1673)


## GMMWindow.lean

### LocalRuns

**Definitions and structures**  `Target` (17), `Target.g` (25), `Target.law` (26), `decideBox` (28), `raw` (31), `decode` (34), `live` (38), `runs` (40), `candidates` (45), `passes` (48), `kept` (51), `branches` (53), `reachable` (55), `active` (58), `program` (80), `execute` (93), `truth` (98), `analyzed` (100), `call` (108)

**Theorems**  `candidate_info` (61), `branch_info` (72), `valid_iff` (111), `frontier_eq` (119), `output_eq` (125)

### Hits

**Definitions and structures**  `PilotHit` (146), `DirHit` (153), `Hits` (161), `Success` (165)

### CovLaw

**Theorems**  `density_factor` (182), `law_factor` (200), `law_covariance` (214), `matrix_gaussian` (220), `matrix_parameters` (274)

### ChartLaw

**Theorems**  `Chart.factor_map` (301), `map_mixture` (313), `Chart.window` (335)

### OracleMeas

**Definitions and structures**  `Fibers` (439)

**Theorems**  `feasibility_closed` (387), `oracle_yes` (427), `const` (446), `branch` (453), `bind` (466), `map` (491), `all` (495), `elim` (511), `measurable` (530), `filter` (533), `refine_fibers` (561), `search_fibers` (572)

### ListFibers

**Theorems**  `fixed_list_fibers` (597), `list_fibers` (643), `observed_measurable` (653), `observed_list_fibers` (671)

### Snap

**Definitions and structures**  `decodeSnap` (695), `snap` (698)

**Theorems**  `snap_countable` (701), `snap_measurable` (706), `snap_cube` (715), `snap_close` (719), `snap_order` (869)

### SnapBoost

**Theorems**  `snapped_boosted_oracle_list` (911)


## GMMHermite.lean

### AxisCoeff

**Definitions and structures**  `axisMoment` (18), `axisCoeff` (22)

**Theorems**  `axisMoment_zero` (24), `axisMoment_one` (27), `axisMoment_succ` (32)

### AxisIntegral

**Theorems**  `axis_coeff` (68)

### TensorParseval

**Definitions and structures**  `tensorCoeff` (92), `coeffVector` (182)

**Theorems**  `tensor_coeff` (97), `Whitens.tensor_coeff` (151), `Whitens.truncation_error` (186), `high_degree` (235), `generated_one` (278), `correction_domain` (293), `truncation_from_series` (313)

### MehlerGrowth

**Definitions and structures**  `a` (356), `b` (357), `c` (359)

**Theorems**  `a_zero` (363), `a_nonneg` (365), `c_nonneg` (369), `step` (373), `geometric` (400), `summable_pair` (433)

### MehlerDiff

**Definitions and structures**  `value` (459), `slope` (460), `cross` (461), `da` (463)

**Theorems**  `da_zero` (466), `da_succ` (468), `da_times` (475), `summable_da` (480), `summable_c` (488), `summable_a_at` (493), `summable_da_at` (509), `series_derivative` (513)

### MehlerODE

**Definitions and structures**  `rate` (613)

**Theorems**  `equations` (589), `rate_eq` (615)

### InfiniteHermite

**Definitions and structures**  `exponent` (648)

**Theorems**  `evaluate` (678), `mehler` (701)

### TensorSeries

**Theorems**  `tensor_series` (740)

### WeightedSeries

**Theorems**  `weighted_series` (774)

### SpectralTruncation

**Theorems**  `tensor_parseval` (804), `spectral_truncation` (820)

### Rotation

**Theorems**  `represent` (1045)

### SpectralData

**Theorems**  `spectral_data_of_aligned` (1087), `spectral_data` (1147), `relative_spectral_data` (1158)

### SpectralInputs

**Theorems**  `trial_psd_inputs` (1191)

### SpectralRank

**Theorems**  `rank_one_of_error` (1253), `approximate_rank_one` (1286)

### SpectralFamily

**Theorems**  `direct_family` (1314), `direct_family` (1355), `trial_direct_family` (1400), `spectral_comparator` (1409)


## GMMSearch.lean

### Certificate

**Definitions and structures**  `stopped` (67)

**Theorems**  `volume_charges` (20), `good_repetitions` (37), `certify` (75), `valid_tree` (121), `execute_spec` (132), `execute_length` (138)

### ChartMeas

**Theorems**  `matrix_inv_measurable` (158), `best_measurable` (188), `grow_measurable` (222), `improve_measurable` (238), `chooseBasis_measurable` (268), `ready_measurable` (276), `chart_measurable` (334), `chart_measurable_entries` (353)

### TransferMeas

**Definitions and structures**  `MeasChart` (374)

**Theorems**  `MeasChart.A` (402), `MeasChart.b` (405), `MeasChart.coord` (408), `MeasChart.act` (417), `MeasChart.dist` (422), `MeasChart.emit` (439)

### AdaptivePi

**Theorems**  `two_stage` (473), `adaptive_pi` (547)

### GoodMeas

**Theorems**  `good_measurable` (603)


## GMMAdaptive.lean

### Early

**Theorems**  `level` (20), `prefix_width` (61)

### Exceptions

**Definitions and structures**  `PilotDraw` (114), `DirDraw` (117), `dirLaw` (119), `labelLaw` (133), `pilotLaw` (146)

**Theorems**  `label_mass` (142), `pilot_observations` (153), `pilot_bound` (159), `dir_bound` (172)

### Tapes

**Definitions and structures**  `Observations` (203), `Tape` (205), `LatentTape` (208), `see` (214), `latentLaw` (217), `tapeLaw` (221)

**Theorems**  `see_law` (236)

### Prefix

**Definitions and structures**  `Agrees` (262)

**Theorems**  `Agrees.mono` (266), `Agrees.region` (269), `Agrees.current` (278), `Agrees.runs` (287), `Agrees.branches` (294), `Agrees.reachable` (312), `Agrees.success` (322)

### Allocation

**Definitions and structures**  `slot` (344), `advance` (357), `stage` (370), `Input` (394), `coarse` (396)

**Theorems**  `distinct_slots` (347), `advance_agrees` (364), `stage_shared` (375), `stage_eq` (383)

### FrontierBound

**Theorems**  `Target.frontier_bound` (423), `Target.slots_bound` (465)

### AdaptiveRun

**Definitions and structures**  `prefixOK` (509)

**Theorems**  `next_level` (512), `conditional_bound` (546)

### TreeMeas

**Definitions and structures**  `RandomData` (591)

**Theorems**  `RandomData.region_meas` (598), `RandomData.chart_meas` (618), `RandomData.runs_fibers` (624), `RandomData.pass_meas` (636), `RandomData.branches_fibers` (663), `RandomData.emit_meas` (674)

### OutputMeas

**Definitions and structures**  `checkedPaths` (744)

**Theorems**  `frontier_fibers` (715), `checkedPaths_fibers` (753), `execution_as_map` (773), `execute_measurable` (779)

### SharedAccuracy

**Theorems**  `shared_bound` (808)

### FromGood

**Theorems**  `from_good` (847)

### ScheduleStep

**Theorems**  `scheduled_parameters` (966), `scheduled_threshold` (989)


## GMMMain.lean

### Coarse

**Definitions and structures**  `Target.inputLaw` (59), `failure` (65)

**Theorems**  `stage_measurable` (17), `coarse_measurable` (50), `failure_measurable` (68), `coarse_bound` (74)

### Complete

**Definitions and structures**  `Experiments` (109), `Target.experiments` (112), `allLists` (124), `estimate` (127)

**Theorems**  `allLists_measurable` (130), `allLists_length` (140), `scale_bound` (147), `density_estimation` (171)

### MainTheorem

**Definitions and structures**  `ofParameters` (212), `base` (216), `tolerance` (217), `cutoff` (218), `fitCount` (219), `learner` (222), `sampleBudget` (225)

**Theorems**  `gaussian_mixtures` (235)

### Budget

**Theorems**  `charged_time` (278)


## GMMLabels.lean

### Labels

**Definitions and structures**  `Label` (20), `Cluster` (21), `Path` (22), `Bases` (23), `entry` (25), `value` (29), `metric` (33), `pick` (36), `Data` (43), `Data.directions` (49), `selected` (52), `terminal` (54), `slot` (62)

**Theorems**  `pick_mem` (39), `terminal_snoc` (59), `distinct_slots` (65)


## GMMSymbols.lean

### Stencil

**Theorems**  `add_shift` (22), `query_translate` (27), `stencil_translate` (33)

### FullPass

**Theorems**  `observed_meas` (51), `closed_lower` (70), `raw_norm_meas` (83), `raw_passes_meas` (92), `entry_meas` (99), `norm_check_meas` (111), `passes_meas` (115), `table_fibers` (124)

### Symbols

**Definitions and structures**  `firstDiff` (212), `accepts` (221), `labelOf` (239), `extract` (248), `coded` (253), `codedTable` (257), `encoded` (264)

**Theorems**  `encoded_index` (269), `encoded_image` (302), `encoded_fibers` (330)

### AxisSelect

**Definitions and structures**  `Input` (358), `Box` (359), `feasible` (361), `lowest` (406), `build` (476), `axis` (525)

**Theorems**  `graph_closed` (364), `closed_exists` (378), `has_closed` (393), `attained` (397), `lowest_spec` (409), `lowest_measurable` (417), `in_cube` (443), `start` (451), `stop_iff` (456), `build_measurable` (482), `build_spec` (500), `axis_spec` (527), `axis_measurable` (534), `stop_measurable` (538), `posDef_measurable` (547)

### FullTree

**Definitions and structures**  `restrictRegion` (571), `backRegion` (576), `region` (582), `current` (583), `ready` (584), `transfer` (594), `emit` (597), `live` (607), `runs` (609), `candidates` (614), `passes` (618), `kept` (621), `branches` (623), `reachable` (627), `active` (630), `bridge` (634), `program` (637), `front` (650), `execute` (652), `Hits` (659), `Success` (663)

**Theorems**  `region_snoc` (586), `emit_snoc` (602)

### VaryMetric

**Theorems**  `pool_fibers` (722), `prune_fibers` (744), `vote_fibers` (751), `together_on_vertices` (757), `components_at_fibers` (799), `components_fibers` (817)

### VaryEq

**Theorems**  `pool_eq` (836), `prune_eq` (851), `vote_eq` (873), `components_at_eq` (885), `components_eq` (902)

### Unrounded

**Theorems**  `exact_dir_bound` (922), `slots_bound` (966)

### BaseTape

**Definitions and structures**  `point` (1008), `bases` (1013)

**Theorems**  `bases_point` (1020), `bases_measurable` (1024)

### OutputVary

**Theorems**  `frontier_fibers` (1077), `checked_paths_fibers` (1099), `execute_measurable` (1128)

### LabelMeas

**Definitions and structures**  `MP` (1159)

**Theorems**  `restore_measurable` (1189), `value_measurable` (1205), `MP.dist` (1215), `MP.reframe` (1221), `factor_measurable` (1231), `MP.emit` (1239)


## GMMFullTree.lean

### FullGeometry

**Definitions and structures**  `truth` (116), `analyzed` (118), `call` (126)

**Theorems**  `region_nested` (21), `region_prefix` (26), `inherited` (33), `transfer_bound` (41), `region_closed_convex` (55), `energy_from_pilot` (63), `keep_central` (72), `decoded_runs` (87), `candidate_info` (94), `branch_info` (107), `valid_iff` (129), `frontier_eq` (138), `output_eq` (146)

### FullVerify

**Definitions and structures**  `stopped` (227)

**Theorems**  `volume_charges` (176), `good_repetitions` (193), `certify` (235), `valid_tree` (284), `execute_spec` (297), `execute_length` (304), `level` (311), `prefix_width` (354)

### SamePast

**Definitions and structures**  `Agrees` (413)

**Theorems**  `Agrees.symm` (417), `Agrees.region` (478), `Agrees.terminal` (489), `Agrees.current` (497), `Agrees.branches` (537), `Agrees.reachable` (556), `Agrees.success` (560)

### FullStage

**Definitions and structures**  `Input` (583), `advance` (589), `stage` (595), `coarse` (619)

**Theorems**  `stage_shared` (603), `stage_bases` (611)

### FullMeas

**Definitions and structures**  `RandomData` (641)

**Theorems**  `RandomData.direction` (650), `RandomData.choice` (654), `RandomData.metric_meas` (657), `RandomData.terminal_meas` (661), `RandomData.region_meas` (670), `RandomData.chart_meas` (692), `RandomData.runs_fibers` (697), `RandomData.pass_meas` (709), `RandomData.branches_fibers` (736), `RandomData.emit_meas` (748), `RandomData.front` (755), `RandomData.execute` (760)

### StageMeas

**Theorems**  `stage_measurable` (782), `coarse_measurable` (812)


## GMMFull.lean

### FullCausal

**Theorems**  `past_front` (21), `advance_past` (27), `stage_past` (37)

### FullRun

**Definitions and structures**  `prefixOK` (96)

**Theorems**  `next_level` (99), `conditional_bound` (149)

### SingleScale

**Definitions and structures**  `failure` (198)

**Theorems**  `failure_measurable` (201), `coarse_bound` (207)

### FullMulti

**Definitions and structures**  `allLists` (248), `estimate` (251)

**Theorems**  `allLists_measurable` (254), `allLists_length` (264), `scale_bound` (271), `density_estimation` (295)

### FullMain

**Definitions and structures**  `learner` (341)

**Theorems**  `gaussian_mixtures` (348), `charged_time` (377)


## GMMGuarantees.lean

### Corollaries

**Definitions and structures**  `Trials` (40), `distribution` (43), `lists` (51), `pilotDraws` (54)

**Theorems**  `one_threshold` (22), `adaptive_references` (60)

### DrawCount

**Definitions and structures**  `ScaleDraw` (130), `AllocatedDraw` (137), `DrawIndex` (140), `AuxiliaryRandomness` (144), `DrawInput` (149), `targetDraws` (154), `internalDraws` (159), `makeInput` (162), `drawEquiv` (169)

**Theorems**  `scaleDraw_card` (201), `allocated_card` (205), `sample_count_exact` (215), `sample_count_le_budget` (222), `sample_count` (232)


## GMMIID.lean

### DrawLaw

**Definitions and structures**  `auxiliaryLaw` (18)

**Theorems**  `draw_law` (183)

### IIDTheorem

**Definitions and structures**  `SampleInput` (257), `iidLearner` (260)

**Theorems**  `iid_gaussian_mixtures` (266)

