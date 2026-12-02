import RamseyK7.KernelCore
import RamseyK7.CertRedWC0
import RamseyK7.CertRedWC1
import RamseyK7.CertRedWC2
import RamseyK7.CertRedWC3
import RamseyK7.CertRedWC4
import RamseyK7.CertRedWC5
import RamseyK7.CertRedWC6
import RamseyK7.CertRedWC7
import RamseyK7.CertRedWC8
import RamseyK7.CertRedWC9
import RamseyK7.CertRedWC10
import RamseyK7.CertRedWC11
import RamseyK7.CertRedWC12
import RamseyK7.CertRedWC13

namespace RamseyK7

set_option maxRecDepth 200000
set_option maxHeartbeats 32000000

def words0_RedW : List (List Nat) := [[0],[2],[3],[4],[5],[6],[7],[71],[215],[251],[260],[315],[324],[350],[353],[365],[366],[369],[370],[413],[414],[417],[418],[429],[430],[433],[434],[459],[468],[504],[519],[571],[580],[606],[609],[621],[622],[625],[626],[669],[670],[673],[674],[685],[686],[689],[690],[715],[724],[760],[775],[827],[836],[862],[865],[877],[878],[881],[882],[925],[926],[929],[930],[941],[942],[945],[946],[971],[980],[1016],[1031]]
def orbits1_RedW : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,2,[(0,some 6)]),
  (5,128,[(5,none),(5,some 2),(5,some 3),(5,some 6),(5,some 9),(5,some 10),(5,some 11),(5,some 12),(5,some 13),(5,some 14),(5,some 16),(5,some 17),(5,some 20),(5,some 21),(5,some 24),(5,some 25),(5,some 27),(5,some 28),(5,some 31),(5,some 32),(5,some 33),(5,some 34),(5,some 36),(5,some 37),(5,some 40),(5,some 41),(5,some 44),(5,some 45),(5,some 47),(5,some 48),(5,some 51),(5,some 52),(5,some 53),(5,some 54),(5,some 56),(5,some 57),(5,some 60),(5,some 61),(5,some 64),(5,some 65),(5,some 67),(5,some 68),(1029,some 2),(1029,some 3),(1029,some 6),(1029,some 9),(1029,some 10),(1029,some 11),(1029,some 12),(1029,some 13),(1029,some 14),(1029,some 16),(1029,some 17),(1029,some 20),(1029,some 21),(1029,some 24),(1029,some 25),(1029,some 27),(1029,some 28),(1029,some 31),(1029,some 32),(1029,some 33),(1029,some 34),(1029,some 36),(1029,some 37),(1029,some 40),(1029,some 41),(1029,some 44),(1029,some 45),(1029,some 47),(1029,some 48),(1029,some 51),(1029,some 52),(1029,some 53),(1029,some 54),(1029,some 56),(1029,some 57),(1029,some 60),(1029,some 61),(1029,some 64),(1029,some 65),(1029,some 67),(1029,some 68),(6,some 9),(6,some 10),(6,some 11),(6,some 12),(6,some 27),(6,some 28),(6,some 31),(6,some 32),(6,some 47),(6,some 48),(6,some 51),(6,some 52),(6,some 67),(6,some 68),(310,some 13),(310,some 14),(310,some 16),(310,some 17),(310,some 20),(310,some 21),(310,some 24),(310,some 25),(1030,some 9),(1030,some 10),(1030,some 11),(1030,some 12),(1030,some 27),(1030,some 28),(1030,some 31),(1030,some 32),(1030,some 47),(1030,some 48),(1030,some 51),(1030,some 52),(1030,some 67),(1030,some 68),(1334,some 13),(1334,some 14),(1334,some 16),(1334,some 17),(1334,some 20),(1334,some 21),(1334,some 24),(1334,some 25)]),
  (15,2,[(15,some 6)]),
  (16,256,[(16,none),(16,some 1),(16,some 4),(16,some 6),(16,some 7),(16,some 9),(16,some 10),(16,some 11),(16,some 12),(16,some 15),(16,some 16),(16,some 17),(16,some 18),(16,some 23),(16,some 24),(16,some 25),(16,some 26),(16,some 29),(16,some 30),(16,some 31),(16,some 32),(16,some 35),(16,some 36),(16,some 37),(16,some 38),(16,some 43),(16,some 44),(16,some 45),(16,some 46),(16,some 49),(16,some 50),(16,some 51),(16,some 52),(16,some 55),(16,some 56),(16,some 57),(16,some 58),(16,some 63),(16,some 64),(16,some 65),(16,some 66),(16,some 69),(16,some 70),(1040,some 1),(1040,some 4),(1040,some 6),(1040,some 7),(1040,some 9),(1040,some 10),(1040,some 11),(1040,some 12),(1040,some 15),(1040,some 16),(1040,some 17),(1040,some 18),(1040,some 23),(1040,some 24),(1040,some 25),(1040,some 26),(1040,some 29),(1040,some 30),(1040,some 31),(1040,some 32),(1040,some 35),(1040,some 36),(1040,some 37),(1040,some 38),(1040,some 43),(1040,some 44),(1040,some 45),(1040,some 46),(1040,some 49),(1040,some 50),(1040,some 51),(1040,some 52),(1040,some 55),(1040,some 56),(1040,some 57),(1040,some 58),(1040,some 63),(1040,some 64),(1040,some 65),(1040,some 66),(1040,some 69),(1040,some 70),(64,some 5),(64,some 6),(64,some 8),(64,some 9),(64,some 10),(64,some 19),(64,some 20),(64,some 21),(64,some 22),(64,some 23),(64,some 24),(64,some 25),(64,some 26),(64,some 27),(64,some 28),(64,some 29),(64,some 30),(64,some 39),(64,some 40),(64,some 41),(64,some 42),(64,some 43),(64,some 44),(64,some 45),(64,some 46),(64,some 47),(64,some 48),(64,some 49),(64,some 50),(64,some 59),(64,some 60),(64,some 61),(64,some 62),(64,some 63),(64,some 64),(64,some 65),(64,some 66),(64,some 67),(64,some 68),(64,some 69),(64,some 70),(32,some 9),(32,some 10),(32,some 11),(32,some 12),(32,some 29),(32,some 30),(32,some 31),(32,some 32),(32,some 49),(32,some 50),(32,some 51),(32,some 52),(32,some 69),(32,some 70),(291,some 15),(291,some 16),(291,some 17),(291,some 18),(291,some 23),(291,some 24),(291,some 25),(291,some 26),(1088,some 5),(1088,some 6),(1088,some 8),(1088,some 9),(1088,some 10),(1088,some 19),(1088,some 20),(1088,some 21),(1088,some 22),(1088,some 23),(1088,some 24),(1088,some 25),(1088,some 26),(1088,some 27),(1088,some 28),(1088,some 29),(1088,some 30),(1088,some 39),(1088,some 40),(1088,some 41),(1088,some 42),(1088,some 43),(1088,some 44),(1088,some 45),(1088,some 46),(1088,some 47),(1088,some 48),(1088,some 49),(1088,some 50),(1088,some 59),(1088,some 60),(1088,some 61),(1088,some 62),(1088,some 63),(1088,some 64),(1088,some 65),(1088,some 66),(1088,some 67),(1088,some 68),(1088,some 69),(1088,some 70),(1056,some 9),(1056,some 10),(1056,some 11),(1056,some 12),(1056,some 29),(1056,some 30),(1056,some 31),(1056,some 32),(1056,some 49),(1056,some 50),(1056,some 51),(1056,some 52),(1056,some 69),(1056,some 70),(1315,some 15),(1315,some 16),(1315,some 17),(1315,some 18),(1315,some 23),(1315,some 24),(1315,some 25),(1315,some 26),(128,some 9),(128,some 10),(128,some 27),(128,some 28),(128,some 29),(128,some 30),(128,some 47),(128,some 48),(128,some 49),(128,some 50),(128,some 67),(128,some 68),(128,some 69),(128,some 70),(469,some 27),(469,some 28),(469,some 29),(469,some 30),(470,some 27),(470,some 28),(470,some 29),(470,some 30),(1152,some 9),(1152,some 10),(1152,some 27),(1152,some 28),(1152,some 29),(1152,some 30),(1152,some 47),(1152,some 48),(1152,some 49),(1152,some 50),(1152,some 67),(1152,some 68),(1152,some 69),(1152,some 70),(1493,some 27),(1493,some 28),(1493,some 29),(1493,some 30),(1494,some 27),(1494,some 28),(1494,some 29),(1494,some 30)]),
  (51,8,[(51,some 0),(51,some 1),(51,some 6),(60,some 1),(60,some 6),(195,some 6),(204,some 6)]),
  (85,80,[(85,none),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 6),(85,some 7),(85,some 8),(85,some 9),(85,some 10),(85,some 13),(85,some 14),(85,some 15),(85,some 18),(85,some 19),(85,some 22),(85,some 24),(85,some 25),(85,some 33),(85,some 34),(85,some 35),(85,some 38),(85,some 39),(85,some 42),(85,some 44),(85,some 45),(85,some 53),(85,some 54),(85,some 55),(85,some 58),(85,some 59),(85,some 62),(85,some 64),(85,some 65),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 6),(1109,some 7),(1109,some 8),(1109,some 9),(1109,some 10),(1109,some 13),(1109,some 14),(1109,some 15),(1109,some 18),(1109,some 19),(1109,some 22),(1109,some 24),(1109,some 25),(1109,some 33),(1109,some 34),(1109,some 35),(1109,some 38),(1109,some 39),(1109,some 42),(1109,some 44),(1109,some 45),(1109,some 53),(1109,some 54),(1109,some 55),(1109,some 58),(1109,some 59),(1109,some 62),(1109,some 64),(1109,some 65),(86,some 4),(86,some 5),(86,some 7),(86,some 8),(86,some 9),(86,some 10),(1110,some 4),(1110,some 5),(1110,some 7),(1110,some 8),(1110,some 9),(1110,some 10)]),
  (240,2,[(240,some 6)]),
  (255,2,[(255,some 6)])]

def words1_RedW_0 : List (List Nat) := [[0],[2],[3],[5],[71],[251],[264],[279],[315],[349],[520],[4],[6],[215],[260],[324],[350],[353],[354],[365],[366],[369],[370],[413]]
def orbits2_RedW_0 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,128,[(5,none),(5,some 2),(5,some 5),(5,some 8),(5,some 11),(5,some 14),(5,some 15),(5,some 16),(5,some 17),(5,some 20),(5,some 21),(1029,some 2),(1029,some 5),(1029,some 8),(1029,some 11),(1029,some 14),(1029,some 15),(1029,some 16),(1029,some 17),(1029,some 20),(1029,some 21),(6,some 5),(6,some 8),(6,some 11),(6,some 14),(6,some 15),(6,some 23),(246,some 8),(246,some 9),(246,some 15),(246,some 18),(246,some 22),(310,some 1),(310,some 10),(310,some 16),(310,some 17),(310,some 20),(310,some 21),(313,some 1),(313,some 10),(339,some 10),(348,some 10),(355,some 10),(364,some 10),(1030,some 5),(1030,some 8),(1030,some 11),(1030,some 14),(1030,some 15),(1030,some 23),(1270,some 8),(1270,some 9),(1270,some 15),(1270,some 18),(1270,some 22),(1334,some 1),(1334,some 10),(1334,some 16),(1334,some 17),(1334,some 20),(1334,some 21),(1337,some 1),(1337,some 10),(1363,some 10),(1372,some 10),(1379,some 10),(1388,some 10),(309,some 10),(309,some 23),(314,some 10),(314,some 23),(403,some 10),(453,some 9),(453,some 10),(453,some 18),(419,some 10),(458,some 10),(428,some 10),(412,some 10),(454,some 10),(822,some 6),(822,some 7),(822,some 9),(822,some 18),(822,some 19),(822,some 22),(822,some 23),(457,some 10),(825,some 23),(851,some 20),(851,some 21),(851,some 23),(860,some 23),(1333,some 10),(1333,some 23),(1338,some 10),(1338,some 23),(1427,some 10),(1477,some 9),(1477,some 10),(1477,some 18),(1443,some 10),(1482,some 10),(1452,some 10),(1436,some 10),(1478,some 10),(1846,some 6),(1846,some 7),(1846,some 9),(1846,some 18),(1846,some 19),(1846,some 22),(1846,some 23),(1481,some 10),(1849,some 23),(1875,some 20),(1875,some 21),(1875,some 23),(1884,some 23),(915,some 6),(915,some 7),(915,some 16),(915,some 17),(1939,some 6),(1939,some 7),(1939,some 16),(1939,some 17)]),
  (15,1,[]),
  (16,256,[(16,none),(16,some 1),(16,some 3),(16,some 4),(16,some 5),(16,some 8),(16,some 14),(16,some 15),(16,some 19),(16,some 20),(16,some 21),(16,some 22),(1040,some 1),(1040,some 3),(1040,some 4),(1040,some 5),(1040,some 8),(1040,some 14),(1040,some 15),(1040,some 19),(1040,some 20),(1040,some 21),(1040,some 22),(64,some 5),(64,some 12),(64,some 13),(64,some 14),(64,some 23),(32,some 4),(32,some 5),(32,some 8),(32,some 14),(32,some 15),(32,some 23),(47,some 23),(227,some 8),(227,some 9),(227,some 15),(227,some 18),(291,some 1),(291,some 10),(291,some 19),(291,some 20),(291,some 21),(291,some 22),(300,some 1),(300,some 10),(373,some 10),(374,some 1),(374,some 10),(377,some 1),(377,some 10),(378,some 1),(378,some 10),(1088,some 5),(1088,some 12),(1088,some 13),(1088,some 14),(1088,some 23),(1056,some 4),(1056,some 5),(1056,some 8),(1056,some 14),(1056,some 15),(1056,some 23),(1071,some 23),(1251,some 8),(1251,some 9),(1251,some 15),(1251,some 18),(1315,some 1),(1315,some 10),(1315,some 19),(1315,some 20),(1315,some 21),(1315,some 22),(1324,some 1),(1324,some 10),(1397,some 10),(1398,some 1),(1398,some 10),(1401,some 1),(1401,some 10),(1402,some 1),(1402,some 10),(179,some 9),(179,some 12),(179,some 13),(179,some 14),(179,some 16),(179,some 17),(179,some 18),(469,some 10),(211,some 8),(211,some 15),(275,some 1),(275,some 10),(275,some 23),(284,some 1),(284,some 10),(284,some 23),(437,some 10),(442,some 10),(464,some 1),(464,some 9),(464,some 10),(464,some 18),(438,some 10),(479,some 1),(479,some 10),(441,some 10),(387,some 10),(387,some 23),(803,some 6),(803,some 7),(803,some 9),(803,some 16),(803,some 17),(803,some 18),(803,some 23),(69,some 1),(74,some 1),(73,some 1),(396,some 10),(812,some 23),(885,some 20),(885,some 21),(885,some 23),(470,some 10),(473,some 10),(474,some 10),(890,some 23),(1203,some 9),(1203,some 12),(1203,some 13),(1203,some 14),(1203,some 16),(1203,some 17),(1203,some 18),(1493,some 10),(1235,some 8),(1235,some 15),(1299,some 1),(1299,some 10),(1299,some 23),(1308,some 1),(1308,some 10),(1308,some 23),(1461,some 10),(1466,some 10),(1488,some 1),(1488,some 9),(1488,some 10),(1488,some 18),(1462,some 10),(1503,some 1),(1503,some 10),(1465,some 10),(1411,some 10),(1411,some 23),(1827,some 6),(1827,some 7),(1827,some 9),(1827,some 16),(1827,some 17),(1827,some 18),(1827,some 23),(1093,some 1),(1098,some 1),(1097,some 1),(1420,some 10),(1836,some 23),(1909,some 20),(1909,some 21),(1909,some 23),(1494,some 10),(1497,some 10),(1498,some 10),(1914,some 23),(486,some 10),(485,some 10),(490,some 10),(489,some 10),(981,some 6),(981,some 7),(981,some 8),(981,some 15),(981,some 16),(981,some 17),(981,some 19),(981,some 22),(480,some 1),(480,some 10),(495,some 1),(495,some 10),(323,some 10),(323,some 19),(323,some 20),(323,some 21),(323,some 22),(332,some 10),(949,some 6),(949,some 7),(949,some 19),(949,some 22),(368,some 10),(383,some 10),(899,some 9),(899,some 18),(899,some 20),(899,some 21),(531,some 1),(540,some 1),(1510,some 10),(1509,some 10),(1514,some 10),(1513,some 10),(2005,some 6),(2005,some 7),(2005,some 8),(2005,some 15),(2005,some 16),(2005,some 17),(2005,some 19),(2005,some 22),(1504,some 1),(1504,some 10),(1519,some 1),(1519,some 10),(1347,some 10),(1347,some 19),(1347,some 20),(1347,some 21),(1347,some 22),(1356,some 10),(1973,some 6),(1973,some 7),(1973,some 19),(1973,some 22),(1392,some 10),(1407,some 10),(1923,some 9),(1923,some 18),(1923,some 20),(1923,some 21),(1555,some 1),(1564,some 1),(997,some 23),(1002,some 23),(725,some 19),(725,some 22),(2021,some 23),(2026,some 23),(1749,some 19),(1749,some 22)]),
  (51,4,[(51,some 0),(51,some 1),(60,some 1)]),
  (85,80,[(85,none),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 11),(85,some 12),(85,some 13),(85,some 14),(85,some 16),(85,some 17),(85,some 19),(85,some 22),(85,some 23),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 11),(1109,some 12),(1109,some 13),(1109,some 14),(1109,some 16),(1109,some 17),(1109,some 19),(1109,some 22),(1109,some 23),(86,some 3),(86,some 4),(86,some 5),(86,some 11),(86,some 12),(86,some 13),(86,some 14),(166,some 9),(166,some 18),(166,some 21),(259,some 10),(268,some 10),(304,some 10),(319,some 10),(448,some 10),(1110,some 3),(1110,some 4),(1110,some 5),(1110,some 11),(1110,some 12),(1110,some 13),(1110,some 14),(1190,some 9),(1190,some 18),(1190,some 21),(1283,some 10),(1292,some 10),(1328,some 10),(1343,some 10),(1472,some 10),(499,some 10),(508,some 10),(463,some 10),(771,some 6),(771,some 7),(771,some 8),(771,some 15),(960,some 6),(960,some 7),(960,some 8),(960,some 15),(1523,some 10),(1532,some 10),(1487,some 10),(1795,some 6),(1795,some 7),(1795,some 8),(1795,some 15),(1984,some 6),(1984,some 7),(1984,some 8),(1984,some 15)]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,4,[(1075,some 0),(1075,some 1),(1084,some 1)]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_0 : List L2NodeL4 := chunkRedW_0

def words1_RedW_1 : List (List Nat) := [[2],[5],[71],[264],[279],[504],[520],[6],[215],[365],[370],[413],[418],[429],[434],[519],[535],[605],[610],[621],[626]]
def orbits2_RedW_1 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,1,[]),
  (10,1,[]),
  (15,1,[]),
  (16,128,[(16,none),(16,some 0),(16,some 1),(16,some 2),(16,some 5),(16,some 9),(16,some 10),(16,some 13),(16,some 14),(16,some 15),(16,some 19),(16,some 20),(1040,some 0),(1040,some 1),(1040,some 2),(1040,some 5),(1040,some 9),(1040,some 10),(1040,some 13),(1040,some 14),(1040,some 15),(1040,some 19),(1040,some 20),(64,some 5),(64,some 7),(64,some 8),(64,some 11),(64,some 12),(64,some 13),(64,some 14),(64,some 15),(32,some 2),(32,some 5),(32,some 15),(480,some 6),(480,some 9),(480,some 10),(480,some 13),(480,some 14),(480,some 16),(480,some 17),(480,some 18),(373,some 6),(373,some 16),(437,some 19),(437,some 20),(629,some 0),(629,some 7),(629,some 8),(634,some 0),(1088,some 5),(1088,some 7),(1088,some 8),(1088,some 11),(1088,some 12),(1088,some 13),(1088,some 14),(1088,some 15),(1056,some 2),(1056,some 5),(1056,some 15),(1504,some 6),(1504,some 9),(1504,some 10),(1504,some 13),(1504,some 14),(1504,some 16),(1504,some 17),(1504,some 18),(1397,some 6),(1397,some 16),(1461,some 19),(1461,some 20),(1653,some 0),(1653,some 7),(1653,some 8),(1658,some 0),(432,some 6),(432,some 7),(432,some 8),(432,some 11),(432,some 12),(432,some 13),(432,some 14),(432,some 15),(432,some 16),(432,some 17),(432,some 18),(432,some 19),(432,some 20),(128,some 19),(128,some 20),(992,some 3),(992,some 4),(133,some 17),(133,some 18),(976,some 0),(991,some 0),(1456,some 6),(1456,some 7),(1456,some 8),(1456,some 11),(1456,some 12),(1456,some 13),(1456,some 14),(1456,some 15),(1456,some 16),(1456,some 17),(1456,some 18),(1456,some 19),(1456,some 20),(1152,some 19),(1152,some 20),(2016,some 3),(2016,some 4),(1157,some 17),(1157,some 18),(2000,some 0),(2015,some 0),(944,some 3),(944,some 4),(37,some 17),(37,some 18),(1968,some 3),(1968,some 4),(1061,some 17),(1061,some 18)]),
  (80,40,[(80,none),(80,some 1),(80,some 2),(80,some 7),(80,some 8),(80,some 9),(80,some 10),(80,some 11),(80,some 12),(80,some 19),(80,some 20),(1104,some 1),(1104,some 2),(1104,some 7),(1104,some 8),(1104,some 9),(1104,some 10),(1104,some 11),(1104,some 12),(1104,some 19),(1104,some 20),(96,some 2),(96,some 7),(96,some 8),(144,some 17),(144,some 18),(309,some 6),(309,some 16),(453,some 6),(453,some 16),(1120,some 2),(1120,some 7),(1120,some 8),(1168,some 17),(1168,some 18),(1333,some 6),(1333,some 16),(1477,some 6),(1477,some 16)]),
  (85,40,[(85,none),(85,some 1),(85,some 2),(85,some 7),(85,some 8),(85,some 9),(85,some 10),(85,some 11),(85,some 12),(85,some 19),(85,some 20),(1109,some 1),(1109,some 2),(1109,some 7),(1109,some 8),(1109,some 9),(1109,some 10),(1109,some 11),(1109,some 12),(1109,some 19),(1109,some 20),(101,some 2),(101,some 7),(101,some 8),(149,some 17),(149,some 18),(304,some 6),(304,some 16),(448,some 6),(448,some 16),(1125,some 2),(1125,some 7),(1125,some 8),(1173,some 17),(1173,some 18),(1328,some 6),(1328,some 16),(1472,some 6),(1472,some 16)]),
  (240,1,[]),
  (245,1,[]),
  (250,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1029,1,[]),
  (1034,1,[]),
  (1039,1,[]),
  (1264,1,[]),
  (1269,1,[]),
  (1274,1,[]),
  (1279,1,[])]
def children2_RedW_1 : List L2NodeL4 := chunkRedW_1 ++ chunkRedW_2

def words1_RedW_2 : List (List Nat) := [[0],[2],[3],[5],[71],[251],[264],[279],[315],[349],[520],[4],[6],[215],[260],[324],[350],[353],[354],[365],[366],[369],[370],[413]]
def orbits2_RedW_2 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,128,[(5,none),(5,some 2),(5,some 5),(5,some 8),(5,some 11),(5,some 14),(5,some 15),(5,some 16),(5,some 17),(5,some 20),(5,some 21),(1029,some 2),(1029,some 5),(1029,some 8),(1029,some 11),(1029,some 14),(1029,some 15),(1029,some 16),(1029,some 17),(1029,some 20),(1029,some 21),(6,some 5),(6,some 8),(6,some 11),(6,some 14),(6,some 15),(6,some 23),(246,some 8),(246,some 9),(246,some 15),(246,some 18),(246,some 22),(310,some 1),(310,some 10),(310,some 16),(310,some 17),(310,some 20),(310,some 21),(313,some 1),(313,some 10),(339,some 10),(348,some 10),(355,some 10),(364,some 10),(1030,some 5),(1030,some 8),(1030,some 11),(1030,some 14),(1030,some 15),(1030,some 23),(1270,some 8),(1270,some 9),(1270,some 15),(1270,some 18),(1270,some 22),(1334,some 1),(1334,some 10),(1334,some 16),(1334,some 17),(1334,some 20),(1334,some 21),(1337,some 1),(1337,some 10),(1363,some 10),(1372,some 10),(1379,some 10),(1388,some 10),(309,some 10),(309,some 23),(314,some 10),(314,some 23),(403,some 10),(453,some 9),(453,some 10),(453,some 18),(419,some 10),(458,some 10),(428,some 10),(412,some 10),(454,some 10),(822,some 6),(822,some 7),(822,some 9),(822,some 18),(822,some 19),(822,some 22),(822,some 23),(457,some 10),(825,some 23),(851,some 20),(851,some 21),(851,some 23),(860,some 23),(1333,some 10),(1333,some 23),(1338,some 10),(1338,some 23),(1427,some 10),(1477,some 9),(1477,some 10),(1477,some 18),(1443,some 10),(1482,some 10),(1452,some 10),(1436,some 10),(1478,some 10),(1846,some 6),(1846,some 7),(1846,some 9),(1846,some 18),(1846,some 19),(1846,some 22),(1846,some 23),(1481,some 10),(1849,some 23),(1875,some 20),(1875,some 21),(1875,some 23),(1884,some 23),(915,some 6),(915,some 7),(915,some 16),(915,some 17),(1939,some 6),(1939,some 7),(1939,some 16),(1939,some 17)]),
  (15,1,[]),
  (16,256,[(16,none),(16,some 1),(16,some 3),(16,some 4),(16,some 5),(16,some 8),(16,some 14),(16,some 15),(16,some 19),(16,some 20),(16,some 21),(16,some 22),(1040,some 1),(1040,some 3),(1040,some 4),(1040,some 5),(1040,some 8),(1040,some 14),(1040,some 15),(1040,some 19),(1040,some 20),(1040,some 21),(1040,some 22),(64,some 5),(64,some 12),(64,some 13),(64,some 14),(64,some 23),(32,some 4),(32,some 5),(32,some 8),(32,some 14),(32,some 15),(32,some 23),(47,some 23),(227,some 8),(227,some 9),(227,some 15),(227,some 18),(291,some 1),(291,some 10),(291,some 19),(291,some 20),(291,some 21),(291,some 22),(300,some 1),(300,some 10),(373,some 10),(374,some 1),(374,some 10),(377,some 1),(377,some 10),(378,some 1),(378,some 10),(1088,some 5),(1088,some 12),(1088,some 13),(1088,some 14),(1088,some 23),(1056,some 4),(1056,some 5),(1056,some 8),(1056,some 14),(1056,some 15),(1056,some 23),(1071,some 23),(1251,some 8),(1251,some 9),(1251,some 15),(1251,some 18),(1315,some 1),(1315,some 10),(1315,some 19),(1315,some 20),(1315,some 21),(1315,some 22),(1324,some 1),(1324,some 10),(1397,some 10),(1398,some 1),(1398,some 10),(1401,some 1),(1401,some 10),(1402,some 1),(1402,some 10),(179,some 9),(179,some 12),(179,some 13),(179,some 14),(179,some 16),(179,some 17),(179,some 18),(469,some 10),(211,some 8),(211,some 15),(275,some 1),(275,some 10),(275,some 23),(284,some 1),(284,some 10),(284,some 23),(437,some 10),(442,some 10),(464,some 1),(464,some 9),(464,some 10),(464,some 18),(438,some 10),(479,some 1),(479,some 10),(441,some 10),(387,some 10),(387,some 23),(803,some 6),(803,some 7),(803,some 9),(803,some 16),(803,some 17),(803,some 18),(803,some 23),(69,some 1),(74,some 1),(73,some 1),(396,some 10),(812,some 23),(885,some 20),(885,some 21),(885,some 23),(470,some 10),(473,some 10),(474,some 10),(890,some 23),(1203,some 9),(1203,some 12),(1203,some 13),(1203,some 14),(1203,some 16),(1203,some 17),(1203,some 18),(1493,some 10),(1235,some 8),(1235,some 15),(1299,some 1),(1299,some 10),(1299,some 23),(1308,some 1),(1308,some 10),(1308,some 23),(1461,some 10),(1466,some 10),(1488,some 1),(1488,some 9),(1488,some 10),(1488,some 18),(1462,some 10),(1503,some 1),(1503,some 10),(1465,some 10),(1411,some 10),(1411,some 23),(1827,some 6),(1827,some 7),(1827,some 9),(1827,some 16),(1827,some 17),(1827,some 18),(1827,some 23),(1093,some 1),(1098,some 1),(1097,some 1),(1420,some 10),(1836,some 23),(1909,some 20),(1909,some 21),(1909,some 23),(1494,some 10),(1497,some 10),(1498,some 10),(1914,some 23),(486,some 10),(485,some 10),(490,some 10),(489,some 10),(981,some 6),(981,some 7),(981,some 8),(981,some 15),(981,some 16),(981,some 17),(981,some 19),(981,some 22),(480,some 1),(480,some 10),(495,some 1),(495,some 10),(323,some 10),(323,some 19),(323,some 20),(323,some 21),(323,some 22),(332,some 10),(949,some 6),(949,some 7),(949,some 19),(949,some 22),(368,some 10),(383,some 10),(899,some 9),(899,some 18),(899,some 20),(899,some 21),(531,some 1),(540,some 1),(1510,some 10),(1509,some 10),(1514,some 10),(1513,some 10),(2005,some 6),(2005,some 7),(2005,some 8),(2005,some 15),(2005,some 16),(2005,some 17),(2005,some 19),(2005,some 22),(1504,some 1),(1504,some 10),(1519,some 1),(1519,some 10),(1347,some 10),(1347,some 19),(1347,some 20),(1347,some 21),(1347,some 22),(1356,some 10),(1973,some 6),(1973,some 7),(1973,some 19),(1973,some 22),(1392,some 10),(1407,some 10),(1923,some 9),(1923,some 18),(1923,some 20),(1923,some 21),(1555,some 1),(1564,some 1),(997,some 23),(1002,some 23),(725,some 19),(725,some 22),(2021,some 23),(2026,some 23),(1749,some 19),(1749,some 22)]),
  (51,4,[(51,some 0),(51,some 1),(60,some 1)]),
  (85,80,[(85,none),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 11),(85,some 12),(85,some 13),(85,some 14),(85,some 16),(85,some 17),(85,some 19),(85,some 22),(85,some 23),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 11),(1109,some 12),(1109,some 13),(1109,some 14),(1109,some 16),(1109,some 17),(1109,some 19),(1109,some 22),(1109,some 23),(86,some 3),(86,some 4),(86,some 5),(86,some 11),(86,some 12),(86,some 13),(86,some 14),(166,some 9),(166,some 18),(166,some 21),(259,some 10),(268,some 10),(304,some 10),(319,some 10),(448,some 10),(1110,some 3),(1110,some 4),(1110,some 5),(1110,some 11),(1110,some 12),(1110,some 13),(1110,some 14),(1190,some 9),(1190,some 18),(1190,some 21),(1283,some 10),(1292,some 10),(1328,some 10),(1343,some 10),(1472,some 10),(499,some 10),(508,some 10),(463,some 10),(771,some 6),(771,some 7),(771,some 8),(771,some 15),(960,some 6),(960,some 7),(960,some 8),(960,some 15),(1523,some 10),(1532,some 10),(1487,some 10),(1795,some 6),(1795,some 7),(1795,some 8),(1795,some 15),(1984,some 6),(1984,some 7),(1984,some 8),(1984,some 15)]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,4,[(1075,some 0),(1075,some 1),(1084,some 1)]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_2 : List L2NodeL4 := chunkRedW_3

def words1_RedW_3 : List (List Nat) := [[0],[3],[6],[215],[264],[279],[459],[520],[4],[350],[353],[413],[414],[417],[418],[468],[535],[605],[606],[609],[610],[669]]
def orbits2_RedW_3 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,64,[(5,none),(5,some 1),(5,some 6),(5,some 8),(5,some 9),(5,some 10),(5,some 12),(5,some 13),(5,some 15),(5,some 18),(5,some 19),(1029,some 1),(1029,some 6),(1029,some 8),(1029,some 9),(1029,some 10),(1029,some 12),(1029,some 13),(1029,some 15),(1029,some 18),(1029,some 19),(6,some 6),(6,some 8),(6,some 15),(6,some 21),(454,some 7),(454,some 9),(454,some 10),(454,some 12),(454,some 13),(454,some 16),(454,some 17),(454,some 20),(454,some 21),(9,some 21),(339,some 16),(403,some 18),(403,some 19),(1030,some 6),(1030,some 8),(1030,some 15),(1030,some 21),(1478,some 7),(1478,some 9),(1478,some 10),(1478,some 12),(1478,some 13),(1478,some 16),(1478,some 17),(1478,some 20),(1478,some 21),(1033,some 21),(1363,some 16),(1427,some 18),(1427,some 19),(966,some 4),(966,some 5),(144,some 17),(144,some 20),(1990,some 4),(1990,some 5),(1168,some 17),(1168,some 20)]),
  (15,1,[]),
  (16,1,[]),
  (21,64,[(21,none),(21,some 1),(21,some 6),(21,some 8),(21,some 9),(21,some 10),(21,some 12),(21,some 13),(21,some 15),(21,some 18),(21,some 19),(1045,some 1),(1045,some 6),(1045,some 8),(1045,some 9),(1045,some 10),(1045,some 12),(1045,some 13),(1045,some 15),(1045,some 18),(1045,some 19),(22,some 6),(22,some 8),(22,some 15),(22,some 21),(470,some 7),(470,some 9),(470,some 10),(470,some 12),(470,some 13),(470,some 16),(470,some 17),(470,some 20),(470,some 21),(25,some 21),(323,some 16),(387,some 18),(387,some 19),(1046,some 6),(1046,some 8),(1046,some 15),(1046,some 21),(1494,some 7),(1494,some 9),(1494,some 10),(1494,some 12),(1494,some 13),(1494,some 16),(1494,some 17),(1494,some 20),(1494,some 21),(1049,some 21),(1347,some 16),(1411,some 18),(1411,some 19),(982,some 4),(982,some 5),(128,some 17),(128,some 20),(2006,some 4),(2006,some 5),(1152,some 17),(1152,some 20)]),
  (31,1,[]),
  (69,40,[(69,none),(69,some 1),(69,some 2),(69,some 3),(69,some 8),(69,some 9),(69,some 10),(69,some 11),(69,some 14),(69,some 18),(69,some 19),(69,some 21),(1093,some 1),(1093,some 2),(1093,some 3),(1093,some 8),(1093,some 9),(1093,some 10),(1093,some 11),(1093,some 14),(1093,some 18),(1093,some 19),(1093,some 21),(70,some 2),(70,some 3),(70,some 8),(133,some 20),(275,some 7),(275,some 16),(464,some 7),(464,some 16),(1094,some 2),(1094,some 3),(1094,some 8),(1157,some 20),(1299,some 7),(1299,some 16),(1488,some 7),(1488,some 16)]),
  (85,40,[(85,none),(85,some 1),(85,some 2),(85,some 3),(85,some 8),(85,some 9),(85,some 10),(85,some 11),(85,some 14),(85,some 18),(85,some 19),(85,some 21),(1109,some 1),(1109,some 2),(1109,some 3),(1109,some 8),(1109,some 9),(1109,some 10),(1109,some 11),(1109,some 14),(1109,some 18),(1109,some 19),(1109,some 21),(86,some 2),(86,some 3),(86,some 8),(149,some 20),(259,some 7),(259,some 16),(448,some 7),(448,some 16),(1110,some 2),(1110,some 3),(1110,some 8),(1173,some 20),(1283,some 7),(1283,some 16),(1472,some 7),(1472,some 16)]),
  (195,2,[(195,some 0)]),
  (211,2,[(211,some 0)]),
  (1024,1,[]),
  (1039,1,[]),
  (1040,1,[]),
  (1055,1,[]),
  (1219,2,[(1219,some 0)]),
  (1235,2,[(1235,some 0)])]
def children2_RedW_3 : List L2NodeL4 := chunkRedW_4 ++ chunkRedW_5

def words1_RedW_4 : List (List Nat) := [[3],[4],[5],[6],[71],[215],[251],[264],[279],[315],[349],[459],[520],[260],[324],[350],[353],[354],[365],[366],[369],[370],[413],[414]]
def orbits2_RedW_4 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (15,1,[]),
  (21,128,[(21,none),(21,some 0),(21,some 1),(21,some 2),(21,some 4),(21,some 11),(21,some 15),(21,some 16),(21,some 18),(21,some 21),(21,some 23),(1045,some 0),(1045,some 1),(1045,some 2),(1045,some 4),(1045,some 11),(1045,some 15),(1045,some 16),(1045,some 18),(1045,some 21),(1045,some 23),(22,some 1),(22,some 2),(22,some 4),(22,some 11),(25,some 11),(25,some 22),(37,some 11),(37,some 22),(42,some 11),(42,some 22),(470,some 12),(470,some 15),(470,some 16),(470,some 18),(470,some 21),(470,some 23),(323,some 12),(332,some 12),(368,some 12),(383,some 12),(387,some 12),(1046,some 1),(1046,some 2),(1046,some 4),(1046,some 11),(1049,some 11),(1049,some 22),(1061,some 11),(1061,some 22),(1066,some 11),(1066,some 22),(1494,some 12),(1494,some 15),(1494,some 16),(1494,some 18),(1494,some 21),(1494,some 23),(1347,some 12),(1356,some 12),(1392,some 12),(1407,some 12),(1411,some 12),(26,some 11),(38,some 11),(41,some 11),(469,some 12),(474,some 12),(474,some 22),(396,some 12),(486,some 12),(486,some 22),(432,some 12),(489,some 12),(489,some 22),(447,some 12),(982,some 7),(982,some 8),(982,some 9),(982,some 10),(982,some 14),(982,some 17),(982,some 19),(982,some 20),(982,some 22),(835,some 8),(835,some 9),(835,some 14),(835,some 23),(844,some 23),(880,some 23),(895,some 23),(1050,some 11),(1062,some 11),(1065,some 11),(1493,some 12),(1498,some 12),(1498,some 22),(1420,some 12),(1510,some 12),(1510,some 22),(1456,some 12),(1513,some 12),(1513,some 22),(1471,some 12),(2006,some 7),(2006,some 8),(2006,some 9),(2006,some 10),(2006,some 14),(2006,some 17),(2006,some 19),(2006,some 20),(2006,some 22),(1859,some 8),(1859,some 9),(1859,some 14),(1859,some 23),(1868,some 23),(1904,some 23),(1919,some 23),(473,some 12),(485,some 12),(490,some 12),(1497,some 12),(1509,some 12),(1514,some 12)]),
  (51,1,[]),
  (60,1,[]),
  (85,80,[(85,none),(85,some 0),(85,some 1),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 6),(85,some 13),(85,some 15),(85,some 16),(85,some 18),(85,some 21),(85,some 22),(1109,some 0),(1109,some 1),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 6),(1109,some 13),(1109,some 15),(1109,some 16),(1109,some 18),(1109,some 21),(1109,some 22),(86,some 1),(86,some 2),(86,some 3),(86,some 4),(86,some 5),(86,some 6),(86,some 13),(89,some 23),(101,some 23),(149,some 20),(259,some 12),(268,some 12),(304,some 12),(319,some 12),(448,some 12),(1110,some 1),(1110,some 2),(1110,some 3),(1110,some 4),(1110,some 5),(1110,some 6),(1110,some 13),(1113,some 23),(1125,some 23),(1173,some 20),(1283,some 12),(1292,some 12),(1328,some 12),(1343,some 12),(1472,some 12),(463,some 12),(499,some 12),(508,some 12),(771,some 7),(771,some 8),(771,some 9),(771,some 11),(771,some 14),(780,some 11),(816,some 11),(831,some 11),(1487,some 12),(1523,some 12),(1532,some 12),(1795,some 7),(1795,some 8),(1795,some 9),(1795,some 11),(1795,some 14),(1804,some 11),(1840,some 11),(1855,some 11)]),
  (195,1,[]),
  (204,1,[]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,1,[]),
  (1084,1,[]),
  (1219,1,[]),
  (1228,1,[]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_4 : List L2NodeL4 := chunkRedW_6 ++ chunkRedW_7

def words1_RedW_5 : List (List Nat) := [[0],[2],[264],[279],[315],[349],[354],[366],[429],[520],[324],[369],[414],[417],[434],[459],[468],[504],[519],[535],[571],[580],[605],[610]]
def orbits2_RedW_5 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,64,[(5,none),(5,some 4),(5,some 7),(5,some 10),(5,some 11),(5,some 12),(5,some 13),(5,some 15),(5,some 16),(5,some 20),(5,some 21),(1029,some 4),(1029,some 7),(1029,some 10),(1029,some 11),(1029,some 12),(1029,some 13),(1029,some 15),(1029,some 16),(1029,some 20),(1029,some 21),(310,some 7),(310,some 9),(310,some 10),(310,some 11),(310,some 12),(310,some 13),(310,some 15),(310,some 16),(310,some 19),(310,some 22),(310,some 23),(403,some 9),(403,some 19),(403,some 22),(403,some 23),(566,some 1),(569,some 1),(1334,some 7),(1334,some 9),(1334,some 10),(1334,some 11),(1334,some 12),(1334,some 13),(1334,some 15),(1334,some 16),(1334,some 19),(1334,some 22),(1334,some 23),(1427,some 9),(1427,some 19),(1427,some 22),(1427,some 23),(1590,some 1),(1593,some 1),(80,some 20),(80,some 21),(822,some 8),(822,some 14),(1104,some 20),(1104,some 21),(1846,some 8),(1846,some 14)]),
  (15,1,[]),
  (16,128,[(16,none),(16,some 1),(16,some 4),(16,some 7),(16,some 8),(16,some 10),(16,some 11),(16,some 14),(16,some 17),(16,some 18),(16,some 20),(16,some 21),(1040,some 1),(1040,some 4),(1040,some 7),(1040,some 8),(1040,some 10),(1040,some 11),(1040,some 14),(1040,some 17),(1040,some 18),(1040,some 20),(1040,some 21),(64,some 8),(64,some 12),(64,some 13),(64,some 14),(64,some 15),(64,some 16),(64,some 17),(64,some 18),(291,some 7),(291,some 8),(291,some 9),(291,some 10),(291,some 11),(291,some 14),(291,some 17),(291,some 18),(291,some 19),(291,some 22),(291,some 23),(437,some 9),(437,some 19),(437,some 22),(437,some 23),(547,some 1),(556,some 1),(1088,some 8),(1088,some 12),(1088,some 13),(1088,some 14),(1088,some 15),(1088,some 16),(1088,some 17),(1088,some 18),(1315,some 7),(1315,some 8),(1315,some 9),(1315,some 10),(1315,some 11),(1315,some 14),(1315,some 17),(1315,some 18),(1315,some 19),(1315,some 22),(1315,some 23),(1461,some 9),(1461,some 19),(1461,some 22),(1461,some 23),(1571,some 1),(1580,some 1),(485,some 9),(485,some 12),(485,some 13),(485,some 14),(485,some 15),(485,some 16),(485,some 17),(485,some 18),(485,some 19),(485,some 20),(485,some 21),(485,some 22),(485,some 23),(470,some 22),(470,some 23),(69,some 20),(69,some 21),(134,some 20),(134,some 21),(803,some 15),(803,some 16),(1509,some 9),(1509,some 12),(1509,some 13),(1509,some 14),(1509,some 15),(1509,some 16),(1509,some 17),(1509,some 18),(1509,some 19),(1509,some 20),(1509,some 21),(1509,some 22),(1509,some 23),(1494,some 22),(1494,some 23),(1093,some 20),(1093,some 21),(1158,some 20),(1158,some 21),(1827,some 15),(1827,some 16),(997,some 2),(997,some 3),(997,some 4),(997,some 5),(997,some 6),(997,some 10),(2021,some 2),(2021,some 3),(2021,some 4),(2021,some 5),(2021,some 6),(2021,some 10)]),
  (51,4,[(51,some 0),(51,some 1),(60,some 1)]),
  (85,1,[]),
  (90,1,[]),
  (102,4,[(102,some 0),(102,some 1),(105,some 1)]),
  (165,1,[]),
  (170,1,[]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,4,[(1075,some 0),(1075,some 1),(1084,some 1)]),
  (1109,1,[]),
  (1114,1,[]),
  (1126,4,[(1126,some 0),(1126,some 1),(1129,some 1)]),
  (1189,1,[]),
  (1194,1,[]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_5 : List L2NodeL4 := chunkRedW_8 ++ chunkRedW_9 ++ chunkRedW_10 ++ chunkRedW_11

def words1_RedW_6 : List (List Nat) := [[0],[2],[3],[5],[71],[251],[264],[279],[315],[349],[520],[4],[6],[215],[260],[324],[350],[353],[354],[365],[366],[369],[370],[413]]
def orbits2_RedW_6 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,128,[(5,none),(5,some 2),(5,some 5),(5,some 8),(5,some 11),(5,some 14),(5,some 15),(5,some 16),(5,some 17),(5,some 20),(5,some 21),(1029,some 2),(1029,some 5),(1029,some 8),(1029,some 11),(1029,some 14),(1029,some 15),(1029,some 16),(1029,some 17),(1029,some 20),(1029,some 21),(6,some 5),(6,some 8),(6,some 11),(6,some 14),(6,some 15),(6,some 23),(246,some 8),(246,some 9),(246,some 15),(246,some 18),(246,some 22),(310,some 1),(310,some 10),(310,some 16),(310,some 17),(310,some 20),(310,some 21),(313,some 1),(313,some 10),(339,some 10),(348,some 10),(355,some 10),(364,some 10),(1030,some 5),(1030,some 8),(1030,some 11),(1030,some 14),(1030,some 15),(1030,some 23),(1270,some 8),(1270,some 9),(1270,some 15),(1270,some 18),(1270,some 22),(1334,some 1),(1334,some 10),(1334,some 16),(1334,some 17),(1334,some 20),(1334,some 21),(1337,some 1),(1337,some 10),(1363,some 10),(1372,some 10),(1379,some 10),(1388,some 10),(309,some 10),(309,some 23),(314,some 10),(314,some 23),(403,some 10),(453,some 9),(453,some 10),(453,some 18),(419,some 10),(458,some 10),(428,some 10),(412,some 10),(454,some 10),(822,some 6),(822,some 7),(822,some 9),(822,some 18),(822,some 19),(822,some 22),(822,some 23),(457,some 10),(825,some 23),(851,some 20),(851,some 21),(851,some 23),(860,some 23),(1333,some 10),(1333,some 23),(1338,some 10),(1338,some 23),(1427,some 10),(1477,some 9),(1477,some 10),(1477,some 18),(1443,some 10),(1482,some 10),(1452,some 10),(1436,some 10),(1478,some 10),(1846,some 6),(1846,some 7),(1846,some 9),(1846,some 18),(1846,some 19),(1846,some 22),(1846,some 23),(1481,some 10),(1849,some 23),(1875,some 20),(1875,some 21),(1875,some 23),(1884,some 23),(915,some 6),(915,some 7),(915,some 16),(915,some 17),(1939,some 6),(1939,some 7),(1939,some 16),(1939,some 17)]),
  (15,1,[]),
  (51,4,[(51,some 0),(51,some 1),(60,some 1)]),
  (85,80,[(85,none),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 11),(85,some 12),(85,some 13),(85,some 14),(85,some 16),(85,some 17),(85,some 19),(85,some 22),(85,some 23),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 11),(1109,some 12),(1109,some 13),(1109,some 14),(1109,some 16),(1109,some 17),(1109,some 19),(1109,some 22),(1109,some 23),(86,some 3),(86,some 4),(86,some 5),(86,some 11),(86,some 12),(86,some 13),(86,some 14),(166,some 9),(166,some 18),(166,some 21),(259,some 10),(268,some 10),(304,some 10),(319,some 10),(448,some 10),(1110,some 3),(1110,some 4),(1110,some 5),(1110,some 11),(1110,some 12),(1110,some 13),(1110,some 14),(1190,some 9),(1190,some 18),(1190,some 21),(1283,some 10),(1292,some 10),(1328,some 10),(1343,some 10),(1472,some 10),(499,some 10),(508,some 10),(463,some 10),(771,some 6),(771,some 7),(771,some 8),(771,some 15),(960,some 6),(960,some 7),(960,some 8),(960,some 15),(1523,some 10),(1532,some 10),(1487,some 10),(1795,some 6),(1795,some 7),(1795,some 8),(1795,some 15),(1984,some 6),(1984,some 7),(1984,some 8),(1984,some 15)]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,4,[(1075,some 0),(1075,some 1),(1084,some 1)]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_6 : List L2NodeL4 := chunkRedW_12

def words1_RedW_7 : List (List Nat) := [[0],[2],[3],[5],[71],[251],[264],[279],[315],[349],[520],[4],[6],[215],[260],[324],[350],[353],[354],[365],[366],[369],[370],[413]]
def orbits2_RedW_7 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(0,1,[]),
  (5,128,[(5,none),(5,some 2),(5,some 5),(5,some 8),(5,some 11),(5,some 14),(5,some 15),(5,some 16),(5,some 17),(5,some 20),(5,some 21),(1029,some 2),(1029,some 5),(1029,some 8),(1029,some 11),(1029,some 14),(1029,some 15),(1029,some 16),(1029,some 17),(1029,some 20),(1029,some 21),(6,some 5),(6,some 8),(6,some 11),(6,some 14),(6,some 15),(6,some 23),(246,some 8),(246,some 9),(246,some 15),(246,some 18),(246,some 22),(310,some 1),(310,some 10),(310,some 16),(310,some 17),(310,some 20),(310,some 21),(313,some 1),(313,some 10),(339,some 10),(348,some 10),(355,some 10),(364,some 10),(1030,some 5),(1030,some 8),(1030,some 11),(1030,some 14),(1030,some 15),(1030,some 23),(1270,some 8),(1270,some 9),(1270,some 15),(1270,some 18),(1270,some 22),(1334,some 1),(1334,some 10),(1334,some 16),(1334,some 17),(1334,some 20),(1334,some 21),(1337,some 1),(1337,some 10),(1363,some 10),(1372,some 10),(1379,some 10),(1388,some 10),(309,some 10),(309,some 23),(314,some 10),(314,some 23),(403,some 10),(453,some 9),(453,some 10),(453,some 18),(419,some 10),(458,some 10),(428,some 10),(412,some 10),(454,some 10),(822,some 6),(822,some 7),(822,some 9),(822,some 18),(822,some 19),(822,some 22),(822,some 23),(457,some 10),(825,some 23),(851,some 20),(851,some 21),(851,some 23),(860,some 23),(1333,some 10),(1333,some 23),(1338,some 10),(1338,some 23),(1427,some 10),(1477,some 9),(1477,some 10),(1477,some 18),(1443,some 10),(1482,some 10),(1452,some 10),(1436,some 10),(1478,some 10),(1846,some 6),(1846,some 7),(1846,some 9),(1846,some 18),(1846,some 19),(1846,some 22),(1846,some 23),(1481,some 10),(1849,some 23),(1875,some 20),(1875,some 21),(1875,some 23),(1884,some 23),(915,some 6),(915,some 7),(915,some 16),(915,some 17),(1939,some 6),(1939,some 7),(1939,some 16),(1939,some 17)]),
  (15,1,[]),
  (51,4,[(51,some 0),(51,some 1),(60,some 1)]),
  (85,80,[(85,none),(85,some 2),(85,some 3),(85,some 4),(85,some 5),(85,some 11),(85,some 12),(85,some 13),(85,some 14),(85,some 16),(85,some 17),(85,some 19),(85,some 22),(85,some 23),(1109,some 2),(1109,some 3),(1109,some 4),(1109,some 5),(1109,some 11),(1109,some 12),(1109,some 13),(1109,some 14),(1109,some 16),(1109,some 17),(1109,some 19),(1109,some 22),(1109,some 23),(86,some 3),(86,some 4),(86,some 5),(86,some 11),(86,some 12),(86,some 13),(86,some 14),(166,some 9),(166,some 18),(166,some 21),(259,some 10),(268,some 10),(304,some 10),(319,some 10),(448,some 10),(1110,some 3),(1110,some 4),(1110,some 5),(1110,some 11),(1110,some 12),(1110,some 13),(1110,some 14),(1190,some 9),(1190,some 18),(1190,some 21),(1283,some 10),(1292,some 10),(1328,some 10),(1343,some 10),(1472,some 10),(499,some 10),(508,some 10),(463,some 10),(771,some 6),(771,some 7),(771,some 8),(771,some 15),(960,some 6),(960,some 7),(960,some 8),(960,some 15),(1523,some 10),(1532,some 10),(1487,some 10),(1795,some 6),(1795,some 7),(1795,some 8),(1795,some 15),(1984,some 6),(1984,some 7),(1984,some 8),(1984,some 15)]),
  (240,1,[]),
  (255,1,[]),
  (1024,1,[]),
  (1039,1,[]),
  (1075,4,[(1075,some 0),(1075,some 1),(1084,some 1)]),
  (1264,1,[]),
  (1279,1,[])]
def children2_RedW_7 : List L2NodeL4 := chunkRedW_13

def targetRedW : Nat := 0x26f8400000000033e2800000000046fd2000000003e05bc000000009a9390000000013b54c400000005a949520000000b6a1d5e00000031e0ac7800000081805e68000001c1b4ffb00000027498833200000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L0_RedW_ok :
    (0 < 2048 && 1039 < 2048 && checkStabN applyRedWPrimN 0 1039 [] words0_RedW &&
     checkOrbitTreesN applyRedWPrimN words0_RedW
       (if true then fun u => ((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       (rm13N 0 &&& rm13N 1039) orbits1_RedW &&
     ((orbits1_RedW.map fun o => (o.1, o.2.1)) == [(0, 2), (5, 128), (15, 2), (16, 256), (51, 8), (85, 80), (240, 2), (255, 2)])) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_0_ok :
    (0 < 2048 && checkStabN applyRedWPrimN 0 1039 [0] words1_RedW_0 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_0
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (0 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 0) orbits2_RedW_0 &&
     ((orbits2_RedW_0.map fun o => (o.1, o.2.1)) == (children2_RedW_0.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_1_ok :
    (5 < 2048 && checkStabN applyRedWPrimN 0 1039 [5] words1_RedW_1 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_1
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (5 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 5) orbits2_RedW_1 &&
     ((orbits2_RedW_1.map fun o => (o.1, o.2.1)) == (children2_RedW_1.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_2_ok :
    (15 < 2048 && checkStabN applyRedWPrimN 0 1039 [15] words1_RedW_2 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_2
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (15 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 15) orbits2_RedW_2 &&
     ((orbits2_RedW_2.map fun o => (o.1, o.2.1)) == (children2_RedW_2.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_3_ok :
    (16 < 2048 && checkStabN applyRedWPrimN 0 1039 [16] words1_RedW_3 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_3
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (16 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 16) orbits2_RedW_3 &&
     ((orbits2_RedW_3.map fun o => (o.1, o.2.1)) == (children2_RedW_3.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_4_ok :
    (51 < 2048 && checkStabN applyRedWPrimN 0 1039 [51] words1_RedW_4 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_4
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (51 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 51) orbits2_RedW_4 &&
     ((orbits2_RedW_4.map fun o => (o.1, o.2.1)) == (children2_RedW_4.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_5_ok :
    (85 < 2048 && checkStabN applyRedWPrimN 0 1039 [85] words1_RedW_5 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_5
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (85 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 85) orbits2_RedW_5 &&
     ((orbits2_RedW_5.map fun o => (o.1, o.2.1)) == (children2_RedW_5.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_6_ok :
    (240 < 2048 && checkStabN applyRedWPrimN 0 1039 [240] words1_RedW_6 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_6
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (240 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 240) orbits2_RedW_6 &&
     ((orbits2_RedW_6.map fun o => (o.1, o.2.1)) == (children2_RedW_6.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_RedW_7_ok :
    (255 < 2048 && checkStabN applyRedWPrimN 0 1039 [255] words1_RedW_7 &&
     checkOrbitTreesN applyRedWPrimN words1_RedW_7
       (if true then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (255 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((rm13N 0 &&& rm13N 1039) &&& rm13N 255) orbits2_RedW_7 &&
     ((orbits2_RedW_7.map fun o => (o.1, o.2.1)) == (children2_RedW_7.map fun c => (c.r2, c.m2)))) = true := by
  rfl

theorem target_RedW_eq :
    2 * (targetRedW_0) + 128 * (targetRedW_1 + targetRedW_2) + 2 * (targetRedW_3) + 256 * (targetRedW_4 + targetRedW_5) + 8 * (targetRedW_6 + targetRedW_7) + 80 * (targetRedW_8 + targetRedW_9 + targetRedW_10 + targetRedW_11) + 2 * (targetRedW_12) + 2 * (targetRedW_13) = targetRedW := by
  rfl

end RamseyK7
