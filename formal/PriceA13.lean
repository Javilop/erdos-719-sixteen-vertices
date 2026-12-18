import Tests16

/- Prices generated from data/a13.json. -/
set_option autoImplicit false
namespace Sauer.Links.Order16

def rowA13 : Prices where
  block := 39759120
  twin := -3303105
  cross := -875042
  step := fun i j => if i = 0 then (if j = 0 then 24246876 else if j = 1 then 25958440 else if j = 2 then 21562746 else if j = 3 then 15504550 else if j = 4 then 7783852 else 0) else if i = 1 then (if j = 1 then 16186 else if j = 3 then 5459270 else if j = 4 then 24718696 else 0) else if i = 2 then (if j = 1 then -10347048 else if j = 4 then -7743960 else 0) else 0
  arm := fun i j => if i = 0 then (if j = 0 then 2751878 else if j = 1 then 4355616 else if j = 2 then 11022478 else 0) else if i = 1 then (if j = 0 then 15814314 else if j = 1 then 10190936 else if j = 2 then 10237122 else 0) else 0
  star := fun i j k => if i = 0 then (if j = 0 then (if k = 0 then 809354 else if k = 1 then 600868 else if k = 2 then -265824 else 0) else if j = 1 then (if k = 0 then 600868 else if k = 1 then 392382 else if k = 2 then -474310 else 0) else if j = 2 then (if k = 0 then -265824 else if k = 1 then -474310 else if k = 2 then -1341002 else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then -1367514 else if k = 1 then -877071 else if k = 2 then -880578 else 0) else if j = 1 then (if k = 0 then -877071 else if k = 1 then -562501 else if k = 2 then -567411 else 0) else if j = 2 then (if k = 0 then -880578 else if k = 1 then -567411 else 0) else 0) else 0
  pair := fun i j k l => if i = 0 then (if j = 0 then (if k = 2 then (if l = 0 then 4856126 else 0) else 0) else if j = 1 then (if k = 1 then (if l = 0 then 7319724 else if l = 1 then -8023986 else 0) else if k = 2 then (if l = 1 then -101220468 else 0) else 0) else if j = 2 then (if k = 0 then (if l = 0 then 74102314 else if l = 1 then 33834692 else 0) else if k = 1 then (if l = 0 then 33975242 else if l = 1 then 96057726 else if l = 2 then 120550466 else 0) else 0) else if j = 3 then (if k = 0 then (if l = 0 then -2802577300 else if l = 1 then -1806124352 else if l = 2 then -918512014 else if l = 3 then -120931832 else 0) else 0) else 0) else if i = 1 then (if j = 0 then (if k = 0 then (if l = 0 then -15630460 else 0) else if k = 1 then (if l = 0 then 31400672 else 0) else if k = 2 then (if l = 0 then 20200660 else 0) else 0) else if j = 1 then (if k = 0 then (if l = 0 then -11992440 else 0) else if k = 1 then (if l = 0 then -17942892 else if l = 1 then -25712106 else 0) else 0) else if j = 2 then (if k = 0 then (if l = 0 then -90061224 else if l = 1 then -33804192 else 0) else if k = 1 then (if l = 0 then -356580306 else if l = 1 then -429531018 else if l = 2 then -491406586 else 0) else 0) else 0) else if i = 2 then (if j = 0 then (if k = 0 then (if l = 0 then 35980038 else 0) else if k = 1 then (if l = 0 then 17637002 else 0) else 0) else if j = 1 then (if k = 0 then (if l = 0 then 727661924 else if l = 1 then 732752120 else 0) else if k = 1 then (if l = 0 then 854332226 else if l = 1 then 848204632 else 0) else if k = 2 then (if l = 0 then 868247790 else if l = 1 then 868247790 else 0) else 0) else 0) else 0
  present := fun i => if i = 0 then 25514354 else if i = 1 then 17355428 else if i = 2 then 8013508 else if i = 3 then 1494068 else if i = 5 then 996046 else if i = 7 then 996046 else if i = 9 then 49631448 else 0
  absent := fun i => if i = 8 then 23965086 else if i = 10 then 27413442 else if i = 12 then 13915564 else 0
  moment := 0
  face := fun i => if i = 1 then 7199134 else if i = 2 then 11400620 else if i = 3 then 16352680 else if i = 4 then 17679562 else if i = 5 then 21984242 else if i = 6 then 25137942 else if i = 7 then 28334328 else if i = 8 then 31377056 else if i = 9 then 34346266 else if i = 10 then 37382254 else if i = 11 then 40148612 else if i = 12 then 42907878 else if i = 13 then 45525190 else 0
  spread := fun i j => if i = 1 then (if j = 0 then 16662286 else if j = 1 then 9184596 else if j = 2 then 5964554 else if j = 3 then 3144756 else if j = 4 then 260388 else if j = 5 then 22966 else 0) else if i = 2 then (if j = 0 then 13272142 else if j = 1 then 9690700 else if j = 2 then 4521718 else if j = 3 then 1760020 else 0) else if i = 3 then (if j = 0 then 7508740 else if j = 1 then 5121112 else if j = 2 then 1675124 else 0) else if i = 4 then (if j = 0 then 6181856 else if j = 1 then 3893112 else if j = 2 then 1363128 else if j = 3 then 275438 else if j = 4 then 275438 else if j = 5 then 275438 else if j = 6 then 275438 else if j = 7 then 275438 else if j = 8 then 275438 else 0) else if i = 5 then (if j = 0 then 1877176 else if j = 1 then 1877176 else if j = 2 then 428846 else 0) else if i = 6 then (if j = 0 then 529746 else if j = 1 then 529746 else if j = 2 then 211530 else 0) else if i = 7 then (if j = 0 then 56306 else if j = 1 then 56306 else if j = 2 then 56306 else 0) else 0
  g := fun i => if i = 0 then 496436624 else if i = 1 then -128 else if i = 2 then 172977674 else if i = 3 then -66 else 0
  v := fun i => if i = 0 then -11893769784 else if i = 1 then -23800930488 else 0
  p := fun i => if i = 0 then -116 else if i = 1 then -76 else if i = 2 then -67723327634 else 0
  t := -46
  f := 0

end Sauer.Links.Order16
