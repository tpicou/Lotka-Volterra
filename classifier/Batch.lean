import DecisionCli

/-! Regression driver. Every fixture is a full argument, including empty strings.
The expected output is computed independently by the Python reference checker. -/
#eval do
  for s in (← IO.FS.lines "cases.txt") do
    IO.println (LVDecision.message (LVDecision.result [s]))
