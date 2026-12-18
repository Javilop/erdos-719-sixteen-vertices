import Tests16

/- Prices generated from data/a16.json. -/
set_option autoImplicit false
namespace Sauer.Links.Order16

def rowA16 : Prices where
  block := 68347884
  twin := -9606179
  cross := -5799754
  step := fun _i _j => 0
  arm := fun i j => if i = 0 then (if j = 0 then -3324054 else 0) else 0
  star := fun i j k => if i = 0 then (if j = 0 then (if k = 0 then 140086 else 0) else 0) else 0
  pair := fun i j k l => if i = 0 then (if j = 0 then (if k = 1 then (if l = 0 then 13508204 else 0) else if k = 2 then (if l = 0 then 17690404 else 0) else if k = 3 then (if l = 0 then -1790402 else 0) else 0) else 0) else 0
  present := fun i => if i = 0 then 180236156 else if i = 1 then 108391290 else if i = 2 then 37031704 else if i = 3 then -32406888 else if i = 4 then -96243334 else if i = 5 then -154266724 else if i = 6 then -212290112 else if i = 7 then -273557228 else if i = 8 then -333202480 else if i = 9 then -392847732 else if i = 10 then -450871120 else if i = 11 then -514223646 else if i = 12 then -596906924 else if i = 13 then -677768620 else 0
  absent := fun i => if i = 1 then 35512072 else if i = 2 then -8355782 else if i = 3 then -52223634 else if i = 4 then -100269378 else if i = 5 then -144137230 else if i = 6 then -172869364 else if i = 7 then -236050826 else if i = 8 then -196812362 else if i = 9 then -323786532 else if i = 10 then -195986048 else if i = 11 then -185131140 else if i = 12 then -166326730 else if i = 13 then -146392518 else if i = 14 then -124156194 else 0
  moment := 2088946
  face := fun i => if i = 1 then 81675182 else if i = 2 then 85242296 else if i = 3 then 91442824 else if i = 4 then 97861440 else if i = 5 then 103520380 else if i = 6 then 111529688 else if i = 7 then 116589390 else if i = 8 then 123693886 else if i = 9 then 131923574 else if i = 10 then 135352878 else if i = 11 then 144513526 else if i = 12 then 147096646 else if i = 13 then 147947658 else 0
  spread := fun i j => if i = 1 then (if j = 0 then 22400468 else if j = 1 then 14415164 else if j = 2 then 6041032 else if j = 3 then 2684344 else 0) else if i = 2 then (if j = 0 then 18833356 else if j = 1 then 12537124 else if j = 2 then 7397734 else if j = 3 then 2095598 else 0) else if i = 3 then (if j = 0 then 12632826 else if j = 1 then 8025668 else if j = 2 then 3580270 else if j = 3 then 856444 else 0) else if i = 4 then (if j = 0 then 6214212 else if j = 1 then 3296126 else if j = 2 then 815094 else if j = 3 then 383622 else 0) else if i = 5 then (if j = 0 then 5590770 else if j = 1 then 3489450 else if j = 2 then 499636 else if j = 3 then 499636 else 0) else if i = 6 then (if j = 0 then 550980 else if j = 1 then 550980 else if j = 2 then 550980 else 0) else if i = 7 then (if j = 0 then 820028 else if j = 1 then 820028 else if j = 2 then 820028 else if j = 3 then 579454 else 0) else if i = 8 then (if j = 0 then 545012 else if j = 1 then 545012 else if j = 2 then 545012 else if j = 3 then 545012 else if j = 4 then 545012 else 0) else 0
  g := fun i => if i = 0 then 149615640 else 0
  v := fun _i => 0
  p := fun i => if i = 0 then -2523307948 else 0
  t := 0
  f := 0

end Sauer.Links.Order16
