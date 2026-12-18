import Tests16

/- Prices generated from data/a15.json. -/
set_option autoImplicit false
namespace Sauer.Links.Order16

def rowA15 : Prices where
  block := 53629476
  twin := -6920133
  cross := -2835766
  step := fun i j => if i = 0 then (if j = 0 then 3719946 else if j = 1 then 5424056 else if j = 2 then -2464124 else if j = 3 then -17484184 else if j = 4 then -43878380 else 0) else 0
  arm := fun i j => if i = 0 then (if j = 0 then 128636 else if j = 1 then 3614766 else 0) else if i = 1 then (if j = 0 then 12388456 else 0) else 0
  star := fun i j k => if i = 0 then (if j = 0 then (if k = 0 then 341411 else if k = 1 then -111786 else 0) else if j = 1 then (if k = 0 then -111786 else if k = 1 then -564983 else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then -1245278 else 0) else 0) else 0
  pair := fun i j k l => if i = 0 then (if j = 0 then (if k = 1 then (if l = 0 then 5279364 else 0) else if k = 2 then (if l = 0 then 13464850 else 0) else 0) else if j = 1 then (if k = 0 then (if l = 0 then -17329596 else if l = 1 then -9856704 else 0) else if k = 1 then (if l = 1 then -740160 else 0) else if k = 2 then (if l = 0 then -86701856 else if l = 1 then -102549822 else 0) else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then (if l = 0 then -13047136 else 0) else if k = 1 then (if l = 0 then 9578870 else 0) else if k = 2 then (if l = 0 then -38614 else 0) else if k = 3 then (if l = 0 then -6035576 else 0) else 0) else 0) else 0
  present := fun i => if i = 0 then 96550610 else if i = 1 then 57159500 else if i = 2 then 23054492 else if i = 3 then -9315590 else if i = 4 then -34325360 else if i = 5 then -57943418 else if i = 6 then -81283514 else if i = 7 then -104623610 else if i = 8 then -128527036 else if i = 9 then -151867132 else if i = 10 then -175207228 else if i = 11 then -199110656 else if i = 12 then -223447986 else 0
  absent := fun i => if i = 1 then 16385960 else if i = 2 then -1560568 else if i = 3 then -19507094 else if i = 4 then -37453622 else if i = 5 then -55400150 else if i = 6 then -73346676 else if i = 7 then -91293204 else if i = 8 then -109239732 else if i = 9 then -127186258 else if i = 10 then -2683592 else if i = 11 then -164639880 else if i = 12 then -185707544 else if i = 13 then -208335774 else if i = 14 then 25837276 else 0
  moment := 780284
  face := fun i => if i = 1 then 41582844 else if i = 2 then 45641706 else if i = 3 then 49534734 else if i = 4 then 54783944 else if i = 5 then 60253662 else if i = 6 then 65998588 else if i = 7 then 71972844 else if i = 8 then 77612234 else if i = 9 then 83181620 else if i = 10 then 88610060 else if i = 11 then 93935994 else if i = 12 then 99450542 else if i = 13 then 105322506 else 0
  spread := fun i j => if i = 1 then (if j = 0 then 37230220 else if j = 1 then 10427324 else if j = 2 then 3753226 else if j = 3 then 1947638 else if j = 4 then 277962 else 0) else if i = 2 then (if j = 0 then 18337146 else if j = 1 then 8614900 else if j = 2 then 3251768 else if j = 3 then 695856 else 0) else if i = 3 then (if j = 0 then 9875664 else if j = 1 then 6968316 else if j = 2 then 3473900 else 0) else if i = 4 then (if j = 0 then 4626452 else if j = 1 then 3965544 else if j = 2 then 2152472 else 0) else if i = 5 then (if j = 0 then 1299750 else if j = 1 then 1299750 else if j = 2 then 985286 else 0) else if i = 10 then (if j = 0 then 528610 else 0) else 0
  g := fun i => if i = 0 then 148344440 else if i = 1 then -8 else 0
  v := fun i => if i = 0 then -5033767544 else if i = 1 then -20357841168 else 0
  p := fun i => if i = 0 then -164 else if i = 1 then -168 else 0
  t := 0
  f := -20

end Sauer.Links.Order16
