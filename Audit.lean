module
import all GMM
import all GMMHeat
import all GMMReferences
import all GMMTaylor
import all GMMConcentration
import all GMMGaussian
import all GMMExtras
import all GMMNode
import all GMMGeometry
import all GMMWindow
import all GMMHermite
import all GMMSearch
import all GMMAdaptive
import all GMMMain
import all GMMLabels
import all GMMSymbols
import all GMMFullTree
import all GMMFull
import all GMMGuarantees
import all GMMIID
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command

/- Inspect every project declaration, including private helpers.
Uses the same transitive dependency collector as #print axioms. -/
set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut project : NameMap ConstantInfo := {}
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut seen : Array Name := #[]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless #[`GMM, `GMMHeat, `GMMReferences, `GMMTaylor, `GMMConcentration, `GMMGaussian, `GMMExtras, `GMMNode, `GMMGeometry, `GMMWindow, `GMMHermite, `GMMSearch, `GMMAdaptive, `GMMMain, `GMMLabels, `GMMSymbols, `GMMFullTree, `GMMFull, `GMMGuarantees, `GMMIID].contains modName do continue
    seen := seen.push modName
    for info in data.constants do
      project := project.insert info.name info
      if let .axiomInfo _ := info then
        throwError "project axiom {info.name}"
      let axs ← collectAxioms info.name
      for a in axs do
        unless allowed.contains a do
          throwError "unapproved dependency {a} in {info.name}"
      count := count + 1
      if let .thmInfo _ := info then thms := thms + 1
  if seen.size != 20 then throwError "some project modules were not inspected"
  if thms == 0 then throwError "no project theorems found"
  logInfo m!"Axiom audit accepted {count} declarations including {thms} theorem entries."
  -- Inspect the transitive graph of the declarations in these modules.
  -- This is a structural check in addition to the kernel and axiom checks.
  for start in [`GMM.Full.iid_gaussian_mixtures, `GMM.Full.iidLearner] do
    let mut work := [start]
    let mut reached : NameSet := {}
    while let c :: cs := work do
      work := cs
      if reached.contains c then continue
      let some info := project.find? c | continue
      reached := reached.insert c
      for dep in info.getUsedConstantsAsSet do
        if project.contains dep && !reached.contains dep then work := dep :: work
    let mut required := [`GMM.Full.learner, `GMM.Full.coarse, `GMM.Full.stage,
      `GMM.Full.encoded, `GMM.Full.axis, `GMM.Full.value]
    let mut excluded := [`GMM.Direction.snap, `GMM.Concrete.coarse,
      `GMM.TreeEvent.FreshNodeTrials, `GMM.Learner.measurable_tree]
    if start == `GMM.Full.iid_gaussian_mixtures then
      required := required ++ [`GMM.Full.gaussian_mixtures, `GMM.Full.draw_law,
        `GMM.Full.sample_count, `GMM.Unwindow.local_list, `GMM.Concrete.Chart.window,
        `GMM.Full.transfer_bound, `GMM.Full.keep_central, `GMM.Concrete.stop_accurate,
        `GMM.Pilot.body_charge, `GMM.Full.volume_charges, `GMM.Pilot.depth_of_charges,
        `GMM.Full.valid_tree, `GMM.Full.execute_spec, `GMM.Full.stage_past,
        `GMM.Full.coarse_measurable, `GMM.Full.coarse_bound, `GMM.Full.conditional_bound,
        `GMM.Full.exact_dir_bound, `GMM.Full.encoded_image, `GMM.Full.encoded_fibers,
        `GMM.Hermite.mehler, `GMM.Hermite.weighted_series, `GMM.Hermite.tensor_parseval,
        `GMM.Pipeline.spectral_data_of_aligned, `GMM.Learner.trial_psd_inputs]
    else
      excluded := excluded ++ [`GMM.Concrete.Target, `GMM.Concrete.Target.g,
        `GMM.Full.analyzed, `GMM.Full.truth, `GMM.Concrete.Target.see]
    for name in required do
      unless reached.contains name do throwError "Missing dependency {name} of {start}"
    for name in excluded do
      unless project.contains name do throwError "Unknown declaration in exclusion test {name}"
      if reached.contains name then throwError "Unexpected dependency {name} of {start}"
    logInfo m!"{start} passed {required.length} inclusion and {excluded.length} exclusion checks."
