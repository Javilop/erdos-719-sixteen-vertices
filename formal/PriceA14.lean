import Tests16

/- Prices generated from data/a14.json. -/
set_option autoImplicit false
namespace Sauer.Links.Order16

def rowA14 : Prices where
  block := 56678250
  twin := -5866688
  cross := -4126344
  step := fun i j => if i = 0 then (if j = 0 then -16605750 else if j = 1 then -8527664 else if j = 2 then -10608528 else if j = 3 then -16819306 else if j = 4 then -35959410 else 0) else if i = 1 then (if j = 1 then 101054746 else if j = 3 then -187579584 else if j = 4 then -458792286 else 0) else 0
  arm := fun i j => if i = 0 then (if j = 0 then 1222868 else if j = 1 then 6235178 else if j = 2 then 5685286 else 0) else if i = 1 then (if j = 0 then 12973974 else if j = 1 then 1951752 else 0) else 0
  star := fun i j k => if i = 0 then (if j = 0 then (if k = 0 then 580114 else if k = 1 then -71486 else 0) else if j = 1 then (if k = 0 then -71486 else if k = 1 then -723087 else if k = 2 then -651600 else 0) else if j = 2 then (if k = 1 then -651600 else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then -1560395 else if k = 1 then -579690 else 0) else if j = 1 then (if k = 0 then -579690 else if k = 1 then -464832 else 0) else 0) else 0
  pair := fun i j k l => if i = 0 then (if j = 0 then (if k = 2 then (if l = 0 then 5257164 else 0) else 0) else if j = 1 then (if k = 0 then (if l = 1 then -135649750 else 0) else if k = 1 then (if l = 0 then 41543616 else if l = 1 then -18395512 else 0) else 0) else if j = 2 then (if k = 0 then (if l = 0 then -161121986 else if l = 1 then 652268080 else if l = 2 then 1453097530 else 0) else if k = 1 then (if l = 0 then -267284248 else if l = 1 then -400313842 else if l = 2 then -543113256 else 0) else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then (if l = 0 then -218102558 else 0) else if k = 1 then (if l = 0 then -98147260 else 0) else if k = 2 then (if l = 0 then 66065872 else 0) else if k = 3 then (if l = 0 then 321370804 else 0) else 0) else if j = 1 then (if k = 0 then (if l = 0 then 478169070 else if l = 1 then 496795922 else 0) else if k = 1 then (if l = 0 then 6025680 else 0) else if k = 2 then (if l = 0 then -1434794894 else if l = 1 then -1431801002 else 0) else 0) else 0) else if i = 2 then (if j = 0 then (if k = 0 then (if l = 0 then -9736794 else 0) else if k = 2 then (if l = 0 then 548500 else 0) else if k = 3 then (if l = 0 then 2137832 else 0) else 0) else 0) else 0
  present := fun i => if i = 0 then 135186446 else if i = 1 then 82923102 else if i = 2 then 30659760 else if i = 3 then -16455848 else if i = 4 then -55302248 else if i = 5 then -91665776 else if i = 6 then -128029304 else if i = 7 then -161797930 else if i = 8 then -193379056 else if i = 9 then -223506012 else if i = 10 then -253645446 else if i = 11 then -287219550 else if i = 12 then -319828366 else if i = 13 then -351471892 else 0
  absent := fun i => if i = 1 then 32999680 else if i = 2 then 2444420 else if i = 3 then -28110838 else if i = 4 then -58666096 else if i = 5 then -89221354 else if i = 6 then -119776614 else if i = 7 then -150331872 else if i = 8 then -180887130 else if i = 9 then -211442388 else if i = 10 then -241997648 else if i = 11 then -272552906 else if i = 12 then -305552584 else if i = 13 then -340996684 else if i = 14 then -378885206 else 0
  moment := 1222210
  face := fun i => if i = 1 then 55905856 else if i = 2 then 60428600 else if i = 3 then 63798558 else if i = 4 then 67145042 else if i = 5 then 70530156 else if i = 6 then 73750462 else if i = 7 then 79049112 else if i = 8 then 82822242 else if i = 9 then 86800336 else if i = 10 then 90911706 else if i = 11 then 94661298 else if i = 12 then 98203096 else if i = 13 then 91704774 else 0
  spread := fun i j => if i = 1 then (if j = 0 then 20238888 else if j = 1 then 20238888 else if j = 2 then 5039184 else if j = 3 then 2858242 else if j = 4 then 510434 else 0) else if i = 2 then (if j = 0 then 15716144 else if j = 1 then 14567384 else if j = 2 then 6617476 else if j = 3 then 1241436 else 0) else if i = 3 then (if j = 0 then 13890242 else if j = 1 then 8590304 else if j = 2 then 3290366 else if j = 3 then 266982 else 0) else if i = 4 then (if j = 0 then 8999702 else if j = 1 then 5421538 else if j = 2 then 2067302 else 0) else if i = 5 then (if j = 0 then 5614588 else if j = 1 then 1457960 else if j = 2 then 1141262 else 0) else if i = 6 then (if j = 0 then 2394280 else if j = 1 then 2394280 else if j = 2 then 865594 else if j = 3 then 194864 else if j = 4 then 194864 else if j = 5 then 194864 else 0) else 0
  g := fun i => if i = 0 then -10 else if i = 1 then -26 else if i = 2 then -96 else 0
  v := fun i => if i = 0 then -10309722316 else if i = 1 then -19202627896 else 0
  p := fun i => if i = 0 then 14 else if i = 1 then 19078005382 else if i = 2 then 1651582772 else 0
  t := -86
  f := 0

end Sauer.Links.Order16
