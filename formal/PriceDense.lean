import Tests16

/- Prices generated from data/dense.json. -/
set_option autoImplicit false
namespace Sauer.Links.Order16

def rowDense : Prices where
  block := 82826932
  twin := -12471170
  cross := -9333908
  step := fun _i _j => 0
  arm := fun i j => if i = 0 then (if j = 0 then -14082 else 0) else 0
  star := fun i j k => if i = 0 then (if j = 0 then (if k = 0 then -91529 else 0) else 0) else 0
  pair := fun i j k l => if i = 0 then (if j = 0 then (if k = 1 then (if l = 0 then 9850192 else 0) else if k = 2 then (if l = 0 then 7046156 else 0) else if k = 3 then (if l = 0 then -10293250 else 0) else 0) else 0) else 0
  present := fun i => if i = 0 then 150490802 else if i = 1 then 102358210 else if i = 2 then 59259052 else if i = 3 then 22754396 else if i = 4 then -4775964 else if i = 5 then -20593960 else if i = 6 then -29106130 else if i = 7 then -38167472 else if i = 8 then -47777986 else if i = 9 then -57937674 else if i = 10 then -68646532 else if i = 11 then -79904564 else if i = 12 then -91711768 else if i = 13 then -104068144 else 0
  absent := fun i => if i = 1 then 4604526 else if i = 2 then -1098344 else if i = 3 then -6864654 else if i = 4 then -13180134 else if i = 5 then -18883006 else if i = 6 then -12234480 else if i = 7 then 12726788 else if i = 8 then -36667666 else if i = 9 then 93274394 else if i = 10 then -48749456 else if i = 11 then -55614108 else if i = 12 then -63027934 else if i = 13 then -70990932 else if i = 14 then 371984848 else 0
  moment := 274586
  face := fun i => if i = 1 then 126209072 else if i = 2 then 137084324 else if i = 3 then 140794638 else if i = 4 then 144044848 else if i = 5 then 148081162 else if i = 6 then 152196508 else if i = 7 then 156181670 else if i = 8 then 160964046 else if i = 9 then 166923750 else if i = 10 then 171196840 else if i = 11 then 175225166 else if i = 12 then 173730778 else if i = 13 then 165147930 else 0
  spread := fun i j => if i = 1 then (if j = 0 then 30049350 else if j = 1 then 17742678 else if j = 2 then 9451268 else if j = 3 then 5932564 else if j = 4 then 3670112 else if j = 5 then 3191058 else if j = 6 then 2064004 else if j = 7 then 1399356 else if j = 8 then 1399356 else if j = 9 then 1399356 else if j = 10 then 1399356 else if j = 11 then 32088 else 0) else if i = 2 then (if j = 0 then 19174098 else if j = 1 then 9898186 else if j = 2 then 9898186 else if j = 3 then 1273532 else 0) else if i = 3 then (if j = 0 then 15463784 else if j = 1 then 7712006 else if j = 2 then 2751162 else if j = 3 then 72422 else if j = 4 then 72422 else if j = 5 then 72422 else if j = 6 then 72422 else if j = 7 then 72422 else if j = 8 then 72422 else if j = 9 then 72422 else 0) else if i = 4 then (if j = 0 then 12213574 else if j = 1 then 6135774 else if j = 2 then 2243574 else 0) else if i = 5 then (if j = 0 then 8177260 else if j = 1 then 3987808 else if j = 2 then 805042 else if j = 3 then 69006 else 0) else if i = 6 then (if j = 0 then 4061912 else if j = 1 then 1527272 else if j = 2 then 428188 else if j = 3 then 428188 else 0) else if i = 7 then (if j = 0 then 76750 else 0) else if i = 8 then (if j = 0 then 50586 else if j = 1 then 50586 else if j = 2 then 50586 else if j = 3 then 50586 else if j = 4 then 50586 else 0) else 0
  g := fun i => if i = 0 then 164711120 else 0
  v := fun _i => 0
  p := fun i => if i = 0 then -2106871280 else 0
  t := -70
  f := 4

end Sauer.Links.Order16
