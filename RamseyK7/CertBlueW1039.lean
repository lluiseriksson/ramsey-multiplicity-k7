import RamseyK7.KernelCore
import RamseyK7.CertBlueW1039C0
import RamseyK7.CertBlueW1039C1
import RamseyK7.CertBlueW1039C2
import RamseyK7.CertBlueW1039C3
import RamseyK7.CertBlueW1039C4

namespace RamseyK7

set_option maxRecDepth 200000
set_option maxHeartbeats 32000000

def words0_BlueW1039 : List (List Nat) := [[0],[2],[3],[5],[8],[9],[10],[4],[6],[11],[12],[13],[1,11,1],[1,0,11,0,1],[1,0,12,0,1],[1,0,13,0,1],[1,2,8,2,1],[1,2,9,2,1],[1,2,10,2,1],[1,2,11,2,1],[1,2,12,2,1],[1,0,2,1,11,1,2,0,1],[16]]
def orbits1_BlueW1039 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(3,96,[(3,some 0),(3,some 2),(3,some 5),(3,some 11),(3,some 15),(3,some 22),(12,some 5),(12,some 11),(12,some 15),(1027,some 5),(1027,some 11),(1027,some 15),(1366,some 2),(1366,some 3),(1366,some 4),(1366,some 6),(1366,some 7),(1366,some 8),(1366,some 9),(1366,some 10),(1366,some 11),(1366,some 12),(1366,some 15),(1366,some 16),(1366,some 21),(1366,some 22),(853,some 2),(853,some 3),(853,some 4),(853,some 6),(853,some 7),(853,some 8),(853,some 9),(853,some 10),(853,some 12),(853,some 15),(853,some 16),(853,some 21),(853,some 22),(870,some 1),(870,some 9),(870,some 10),(870,some 21),(870,some 22),(1369,some 8),(1369,some 11),(1369,some 12),(1369,some 15),(1369,some 16),(858,some 8),(858,some 15),(858,some 16),(873,some 1),(342,some 11),(342,some 15),(1877,some 8),(1877,some 15),(1894,some 1),(341,some 3),(341,some 4),(341,some 8),(341,some 10),(341,some 16),(341,some 21),(358,some 10),(361,some 8),(361,some 16),(1536,some 22),(1587,some 1),(1587,some 22),(1878,some 10),(1878,some 12),(1878,some 16),(1878,some 21),(1893,some 9),(1893,some 10),(1893,some 21),(1898,some 8),(1941,some 22),(48,some 1),(48,some 22),(918,some 15),(1596,some 1),(63,some 1),(921,some 15),(563,some 1),(1072,some 1),(1942,some 15),(1429,some 15),(1962,some 5),(1962,some 11),(1962,some 15),(1957,some 5),(1945,some 5),(1449,some 11)]),
  (19,128,[(19,some 0),(19,some 1),(19,some 2),(19,some 3),(19,some 4),(19,some 5),(19,some 10),(19,some 11),(19,some 12),(19,some 13),(19,some 14),(19,some 16),(19,some 21),(19,some 22),(28,some 1),(28,some 5),(28,some 10),(28,some 11),(28,some 12),(28,some 13),(28,some 16),(67,some 2),(67,some 5),(67,some 8),(67,some 10),(67,some 11),(67,some 15),(67,some 16),(67,some 17),(67,some 21),(67,some 22),(1043,some 3),(1043,some 4),(1043,some 5),(1043,some 11),(1043,some 16),(35,some 10),(35,some 12),(35,some 13),(35,some 14),(35,some 15),(35,some 16),(35,some 21),(44,some 1),(44,some 10),(44,some 12),(44,some 13),(44,some 15),(44,some 16),(1350,some 2),(1350,some 7),(1350,some 8),(1350,some 22),(748,some 13),(748,some 15),(837,some 2),(837,some 6),(837,some 7),(837,some 8),(837,some 9),(837,some 22),(544,some 1),(544,some 21),(1568,some 1),(1772,some 1),(1772,some 15),(224,some 15),(224,some 22),(1763,some 1),(1763,some 15),(76,some 5),(76,some 11),(76,some 15),(76,some 16),(76,some 17),(842,some 8),(559,some 1),(1583,some 1),(239,some 15),(1091,some 8),(1091,some 11),(1091,some 15),(1091,some 16),(278,some 2),(278,some 3),(278,some 4),(278,some 6),(278,some 7),(278,some 9),(278,some 11),(278,some 12),(278,some 15),(278,some 18),(278,some 19),(131,some 10),(131,some 16),(131,some 22),(700,some 16),(789,some 4),(789,some 6),(789,some 7),(789,some 9),(789,some 12),(789,some 17),(789,some 22),(806,some 1),(806,some 9),(806,some 17),(806,some 22),(176,some 22),(732,some 5),(732,some 11),(1756,some 1),(1756,some 5),(1756,some 11),(838,some 8),(208,some 5),(140,some 16),(723,some 11),(1567,some 1),(1247,some 1),(1232,some 1),(281,some 12),(1301,some 3),(1301,some 4),(790,some 19),(793,some 19)]),
  (53,64,[(53,some 1),(53,some 2),(53,some 3),(53,some 5),(53,some 7),(53,some 12),(53,some 13),(53,some 15),(53,some 16),(53,some 17),(53,some 22),(197,some 3),(197,some 5),(197,some 7),(197,some 12),(197,some 13),(197,some 15),(197,some 17),(197,some 22),(54,some 7),(54,some 11),(54,some 12),(54,some 13),(54,some 17),(54,some 22),(1077,some 15),(1077,some 16),(1376,some 3),(1376,some 4),(1376,some 8),(1376,some 9),(1376,some 10),(1376,some 18),(1376,some 20),(1376,some 21),(1376,some 22),(57,some 12),(57,some 13),(57,some 16),(518,some 0),(518,some 11),(518,some 16),(518,some 22),(1542,some 16),(1872,some 4),(1872,some 9),(1872,some 10),(1872,some 20),(1872,some 22),(198,some 11),(198,some 22),(352,some 8),(352,some 22),(1221,some 15),(1424,some 22),(201,some 12),(201,some 13),(758,some 0),(758,some 22),(1952,some 22),(400,some 22),(58,some 15),(1360,some 20)]),
  (83,64,[(83,some 0),(83,some 2),(83,some 3),(83,some 4),(83,some 5),(83,some 8),(83,some 11),(83,some 12),(83,some 13),(83,some 17),(83,some 22),(92,some 5),(92,some 8),(92,some 11),(92,some 12),(92,some 13),(92,some 17),(1107,some 3),(1107,some 4),(1107,some 8),(1107,some 11),(99,some 8),(99,some 12),(99,some 13),(99,some 15),(108,some 8),(108,some 12),(108,some 13),(108,some 15),(262,some 2),(262,some 7),(262,some 10),(262,some 16),(262,some 18),(262,some 20),(262,some 21),(147,some 12),(147,some 13),(147,some 15),(147,some 22),(773,some 6),(773,some 7),(773,some 9),(773,some 10),(773,some 20),(773,some 22),(608,some 1),(1632,some 1),(1286,some 16),(156,some 12),(156,some 13),(623,some 1),(1647,some 1),(1123,some 8),(1132,some 8),(163,some 5),(163,some 11),(163,some 17),(774,some 10),(774,some 16),(774,some 20),(172,some 11),(777,some 16)]),
  (117,128,[(117,some 1),(117,some 2),(117,some 3),(117,some 5),(117,some 7),(117,some 8),(117,some 10),(117,some 12),(117,some 13),(117,some 14),(117,some 15),(117,some 21),(117,some 22),(213,some 2),(213,some 3),(213,some 4),(213,some 5),(213,some 7),(213,some 8),(213,some 10),(213,some 17),(213,some 21),(213,some 22),(118,some 5),(118,some 7),(118,some 8),(118,some 10),(118,some 11),(118,some 12),(118,some 13),(118,some 14),(118,some 21),(118,some 22),(1141,some 5),(1141,some 8),(1141,some 15),(1141,some 21),(288,some 3),(288,some 4),(288,some 9),(288,some 16),(288,some 22),(121,some 8),(121,some 10),(121,some 12),(121,some 13),(181,some 11),(181,some 22),(650,some 11),(650,some 13),(582,some 0),(582,some 1),(582,some 21),(582,some 22),(1606,some 1),(1606,some 11),(1674,some 1),(1674,some 11),(1808,some 1),(1808,some 3),(1808,some 4),(1808,some 9),(1808,some 16),(1808,some 22),(1669,some 1),(1669,some 11),(214,some 3),(214,some 4),(214,some 7),(214,some 10),(214,some 11),(214,some 15),(214,some 17),(214,some 21),(214,some 22),(229,some 10),(229,some 17),(229,some 21),(229,some 22),(234,some 1),(234,some 11),(234,some 15),(1408,some 8),(1408,some 16),(1408,some 18),(1408,some 19),(1408,some 22),(554,some 11),(554,some 15),(384,some 8),(384,some 9),(384,some 16),(384,some 22),(122,some 5),(122,some 15),(182,some 5),(182,some 15),(649,some 5),(649,some 15),(800,some 16),(1605,some 1),(1673,some 1),(1673,some 5),(1673,some 15),(1670,some 1),(784,some 1),(646,some 15),(1610,some 1),(995,some 0),(995,some 22),(1209,some 1),(585,some 1),(534,some 22),(1206,some 1),(1578,some 11),(1578,some 15),(1856,some 22),(230,some 5),(230,some 17),(233,some 5),(233,some 17),(553,some 5),(553,some 17),(896,some 16),(947,some 22),(550,some 5),(538,some 5)])]

def words1_BlueW1039_0 : List (List Nat) := [[2],[10],[11],[12],[1,11,1],[1,0,2,1,11,1,2,0,1],[3,5],[5,3],[3,8],[3,4],[16,3,0],[0,3,16],[1,0,11,0,1],[1,0,12,0,1],[1,2,10,2,1],[1,2,11,2,1],[1,2,12,2,1]]
def orbits2_BlueW1039_0 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(53,32,[(53,some 0),(53,some 4),(53,some 5),(53,some 6),(53,some 7),(53,some 9),(53,some 10),(53,some 12),(197,some 4),(197,some 5),(197,some 6),(197,some 7),(197,some 9),(197,some 10),(197,some 12),(518,some 6),(518,some 7),(518,some 9),(518,some 11),(1077,some 9),(1077,some 10),(58,some 12),(1081,some 12),(758,some 6),(758,some 7),(758,some 9),(758,some 11),(1221,some 9),(1221,some 10),(202,some 12),(1225,some 12)]),
  (117,64,[(117,some 0),(117,some 1),(117,some 3),(117,some 4),(117,some 5),(117,some 6),(117,some 7),(117,some 9),(117,some 10),(117,some 12),(117,some 13),(213,some 3),(213,some 5),(213,some 6),(213,some 8),(213,some 9),(213,some 10),(213,some 11),(213,some 14),(1141,some 5),(1141,some 9),(1141,some 10),(650,some 4),(650,some 6),(650,some 7),(650,some 10),(650,some 12),(582,some 0),(582,some 5),(582,some 6),(582,some 7),(582,some 9),(582,some 11),(1669,some 0),(1669,some 6),(1669,some 12),(118,some 0),(122,some 12),(1145,some 12),(1606,some 0),(1674,some 0),(554,some 6),(554,some 10),(554,some 11),(230,some 10),(230,some 11),(230,some 14),(233,some 14),(218,some 14),(1241,some 14),(185,some 6),(185,some 7),(185,some 11),(649,some 0),(1670,some 12),(534,some 10),(534,some 11),(581,some 0),(1573,some 8),(1573,some 11),(214,some 6),(214,some 8),(586,some 0)]),
  (261,32,[(261,some 1),(261,some 2),(261,some 3),(261,some 4),(261,some 5),(261,some 6),(261,some 7),(261,some 9),(261,some 10),(261,some 14),(261,some 16),(773,some 3),(773,some 5),(773,some 6),(773,some 7),(773,some 10),(773,some 16),(778,some 3),(778,some 6),(778,some 12),(778,some 14),(1018,some 6),(1018,some 7),(1018,some 9),(1018,some 10),(1285,some 10),(2037,some 7),(506,some 6),(506,some 7),(506,some 10),(1525,some 7)]),
  (277,64,[(277,some 0),(277,some 1),(277,some 2),(277,some 3),(277,some 4),(277,some 6),(277,some 8),(277,some 9),(277,some 10),(277,some 11),(277,some 14),(277,some 15),(325,some 1),(325,some 2),(325,some 3),(325,some 6),(325,some 7),(325,some 9),(325,some 10),(789,some 0),(789,some 8),(789,some 10),(789,some 11),(789,some 15),(794,some 0),(794,some 14),(794,some 15),(1301,some 2),(1301,some 10),(1301,some 11),(806,some 0),(806,some 10),(806,some 11),(294,some 0),(294,some 10),(294,some 11),(297,some 0),(297,some 14),(281,some 14),(281,some 15),(278,some 14),(278,some 15),(1830,some 0),(1861,some 6),(1861,some 7),(1861,some 10),(1866,some 6),(1349,some 9),(1349,some 10),(809,some 0),(793,some 15),(790,some 15),(1318,some 0),(1321,some 0),(902,some 6),(902,some 7),(902,some 11),(390,some 2),(390,some 6),(390,some 7),(390,some 11),(393,some 6),(1834,some 0)]),
  (341,32,[(341,some 1),(341,some 2),(341,some 3),(341,some 4),(341,some 5),(341,some 6),(341,some 8),(341,some 9),(341,some 10),(341,some 11),(1877,some 3),(1877,some 5),(1877,some 8),(1877,some 10),(1877,some 11),(1962,some 4),(1962,some 6),(1962,some 8),(1962,some 10),(1962,some 11),(1894,some 5),(1894,some 10),(1894,some 11),(358,some 10),(358,some 11),(426,some 10),(426,some 11),(409,some 10),(409,some 11),(1945,some 10),(1945,some 11)]),
  (853,32,[(853,some 1),(853,some 2),(853,some 3),(853,some 4),(853,some 5),(853,some 6),(853,some 8),(853,some 9),(853,some 10),(853,some 11),(1365,some 3),(1365,some 5),(1365,some 8),(1365,some 10),(1365,some 11),(1450,some 4),(1450,some 6),(1450,some 8),(1450,some 10),(1450,some 11),(1382,some 5),(1382,some 10),(1382,some 11),(870,some 10),(870,some 11),(938,some 10),(938,some 11),(921,some 10),(921,some 11),(1433,some 10),(1433,some 11)]),
  (1036,1,[]),
  (1072,4,[(1072,some 0),(1072,some 10),(1216,some 10)]),
  (1267,1,[]),
  (1276,1,[])]
def children2_BlueW1039_0 : List L2NodeL4 := chunkBlueW1039_0

def words1_BlueW1039_1 : List (List Nat) := [[10],[11],[1,2,10,2,1],[3,4],[3,6],[6,3],[3,1,0,13,0,1],[1,0,13,0,1,3],[16,3,0],[0,3,16],[16,6,0],[1,0,2,1,11,1,2,12,0,1,0],[16,1,0,13,0,1,0]]
def orbits2_BlueW1039_1 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(35,48,[(35,some 6),(35,some 7),(35,some 8),(35,some 12),(1861,some 0),(1861,some 1),(1861,some 3),(1861,some 4),(1861,some 8),(1861,some 10),(1861,some 12),(838,some 0),(838,some 1),(838,some 3),(838,some 4),(838,some 8),(838,some 10),(1862,some 0),(1862,some 1),(1862,some 4),(325,some 4),(325,some 6),(325,some 10),(325,some 12),(330,some 4),(330,some 10),(1866,some 4),(1866,some 7),(1926,some 7),(1865,some 6),(1930,some 6),(1930,some 7),(842,some 0),(842,some 1),(1350,some 4),(1350,some 7),(1350,some 10),(1353,some 4),(1353,some 7),(1353,some 10),(841,some 4),(902,some 7),(1925,some 12),(390,some 6),(394,some 7),(1413,some 7),(1418,some 7)]),
  (48,48,[(48,some 6),(48,some 7),(48,some 8),(48,some 12),(1878,some 0),(1878,some 1),(1878,some 3),(1878,some 4),(1878,some 10),(1877,some 0),(1877,some 1),(1877,some 10),(1882,some 4),(342,some 4),(342,some 6),(342,some 7),(342,some 10),(342,some 12),(345,some 4),(345,some 6),(345,some 7),(345,some 10),(345,some 12),(1941,some 7),(341,some 6),(346,some 6),(1946,some 7),(405,some 6),(405,some 7),(405,some 12),(1365,some 0),(1365,some 1),(1365,some 10),(406,some 6),(406,some 7),(410,some 6),(410,some 7),(1366,some 0),(1366,some 1),(1430,some 0),(1430,some 1),(853,some 6),(853,some 10),(853,some 12),(858,some 10),(918,some 6),(921,some 6)]),
  (99,32,[(99,some 0),(99,some 4),(99,some 5),(99,some 6),(99,some 7),(99,some 11),(99,some 12),(1123,some 6),(1123,some 11),(1187,some 11),(163,some 11),(1797,some 0),(1797,some 1),(1797,some 2),(1797,some 3),(1797,some 8),(1797,some 10),(774,some 0),(774,some 1),(774,some 2),(774,some 3),(1798,some 1),(773,some 1),(1285,some 6),(1285,some 12),(261,some 6),(261,some 12),(608,some 4),(608,some 5),(608,some 10),(623,some 4)]),
  (112,32,[(112,some 0),(112,some 4),(112,some 5),(112,some 6),(112,some 7),(112,some 8),(112,some 10),(112,some 12),(1136,some 6),(1136,some 7),(1136,some 8),(1136,some 10),(1136,some 12),(1814,some 0),(1814,some 1),(1814,some 2),(1814,some 3),(1813,some 0),(1813,some 1),(1813,some 2),(1818,some 2),(1818,some 4),(790,some 1),(1302,some 6),(1302,some 12),(1305,some 6),(1305,some 12),(1651,some 4),(1651,some 5),(1660,some 4),(1660,some 5)]),
  (197,32,[(197,some 2),(197,some 3),(197,some 4),(197,some 5),(197,some 6),(197,some 8),(197,some 12),(1221,some 3),(1221,some 6),(1221,some 8),(1221,some 12),(1952,some 0),(1952,some 1),(1952,some 2),(1952,some 4),(1952,some 5),(1952,some 10),(943,some 0),(943,some 4),(416,some 4),(416,some 5),(416,some 10),(431,some 5),(1376,some 6),(1376,some 7),(1376,some 12),(352,some 6),(352,some 7),(352,some 12),(1391,some 6),(367,some 6)]),
  (213,32,[(213,some 2),(213,some 3),(213,some 4),(213,some 5),(213,some 7),(213,some 8),(1237,some 3),(1237,some 7),(1237,some 8),(218,some 7),(947,some 0),(947,some 1),(947,some 2),(947,some 4),(947,some 5),(1242,some 7),(1971,some 1),(956,some 4),(956,some 5),(1459,some 4),(1459,some 5),(1468,some 4),(1468,some 5),(1395,some 6),(1395,some 7),(1395,some 12),(371,some 6),(1404,some 6),(1404,some 7),(1404,some 12),(380,some 6)]),
  (582,16,[(582,some 3),(582,some 4),(582,some 6),(582,some 7),(582,some 9),(582,some 10),(585,some 4),(585,some 7),(585,some 10),(645,some 7),(1312,some 0),(1312,some 1),(650,some 7),(1507,some 0),(1507,some 1)]),
  (1052,1,[]),
  (1232,2,[(1232,some 8)])]
def children2_BlueW1039_1 : List L2NodeL4 := chunkBlueW1039_1

def words1_BlueW1039_2 : List (List Nat) := [[0],[10],[11],[12],[5,6],[6,5],[5,13],[13,5],[1,2,8,2,1,3,2],[2,3,1,2,8,2,1],[3,16,4,5],[1,0,12,0,1],[5,1,2,10,2,1],[5,1,2,12,2,1],[5,1,0,2,0,2,1],[5,1,0,2,12,2,0,1],[5,1,0,2,1,11,1,2,0,1],[2,10,2],[2,11,2]]
def orbits2_BlueW1039_2 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(3,48,[(3,some 0),(3,some 6),(3,some 7),(3,some 12),(12,some 6),(12,some 7),(12,some 12),(1893,some 1),(1893,some 2),(1893,some 3),(1893,some 4),(1893,some 12),(1893,some 13),(1893,some 14),(1893,some 16),(1877,some 1),(1877,some 2),(1877,some 3),(1877,some 4),(1877,some 12),(1877,some 13),(1877,some 14),(1877,some 16),(1898,some 3),(1898,some 4),(1898,some 12),(1898,some 14),(1882,some 3),(1882,some 4),(1882,some 12),(1882,some 14),(357,some 6),(357,some 13),(357,some 16),(362,some 6),(410,some 6),(1941,some 7),(1445,some 7),(341,some 7),(341,some 13),(341,some 16),(346,some 7),(426,some 7),(1429,some 6),(1946,some 7),(938,some 6),(933,some 6)]),
  (54,48,[(54,some 0),(54,some 6),(54,some 7),(54,some 10),(57,some 6),(57,some 7),(57,some 10),(848,some 1),(848,some 2),(848,some 3),(848,some 4),(848,some 10),(848,some 12),(848,some 13),(848,some 14),(848,some 16),(864,some 1),(864,some 2),(864,some 3),(864,some 4),(864,some 10),(864,some 12),(864,some 13),(864,some 14),(864,some 16),(863,some 3),(863,some 4),(863,some 12),(879,some 3),(879,some 4),(879,some 12),(1360,some 6),(1360,some 13),(1360,some 16),(1375,some 6),(1455,some 6),(928,some 7),(400,some 7),(1376,some 7),(1376,some 13),(1376,some 16),(1391,some 7),(1439,some 7),(416,some 6),(943,some 7),(1951,some 6),(1936,some 6)]),
  (67,64,[(67,some 0),(67,some 1),(67,some 3),(67,some 4),(67,some 5),(67,some 6),(67,some 7),(67,some 8),(67,some 9),(67,some 13),(67,some 16),(76,some 1),(76,some 3),(76,some 4),(76,some 5),(76,some 6),(76,some 7),(76,some 8),(76,some 9),(1091,some 6),(1091,some 7),(700,some 4),(700,some 5),(700,some 8),(700,some 9),(131,some 8),(131,some 9),(131,some 16),(1155,some 16),(1829,some 1),(1829,some 2),(1829,some 8),(1829,some 9),(1829,some 12),(1829,some 17),(1829,some 18),(1813,some 2),(1813,some 8),(1813,some 9),(1813,some 17),(1813,some 18),(1248,some 10),(1248,some 13),(1248,some 15),(1248,some 16),(224,some 10),(224,some 16),(1715,some 8),(1715,some 9),(1100,some 6),(1100,some 7),(1834,some 8),(1834,some 9),(1818,some 8),(1818,some 9),(1567,some 6),(543,some 6),(1317,some 8),(1317,some 9),(1322,some 8),(1322,some 9),(1301,some 8),(1301,some 9)]),
  (118,64,[(118,some 0),(118,some 1),(118,some 3),(118,some 4),(118,some 5),(118,some 6),(118,some 7),(118,some 8),(118,some 9),(118,some 11),(118,some 16),(121,some 1),(121,some 3),(121,some 4),(121,some 5),(121,some 6),(121,some 7),(121,some 8),(121,some 9),(1142,some 6),(1142,some 7),(649,some 4),(649,some 5),(649,some 8),(649,some 9),(1206,some 8),(1206,some 9),(1206,some 16),(182,some 16),(784,some 1),(784,some 2),(784,some 8),(784,some 9),(784,some 10),(784,some 12),(784,some 17),(784,some 18),(800,some 2),(800,some 8),(800,some 9),(800,some 10),(800,some 17),(800,some 18),(1237,some 13),(1237,some 16),(213,some 13),(213,some 16),(1670,some 8),(1670,some 9),(1209,some 8),(1209,some 9),(799,some 8),(799,some 9),(815,some 8),(815,some 9),(1578,some 6),(554,some 6),(272,some 8),(272,some 9),(287,some 8),(287,some 9),(288,some 8),(288,some 9)]),
  (262,16,[(262,some 0),(262,some 1),(262,some 2),(262,some 3),(262,some 6),(262,some 7),(262,some 8),(262,some 16),(265,some 6),(265,some 7),(265,some 8),(608,some 4),(1616,some 4),(623,some 4),(1631,some 4)]),
  (1082,1,[]),
  (1221,1,[]),
  (1226,1,[])]
def children2_BlueW1039_2 : List L2NodeL4 := chunkBlueW1039_2

def words1_BlueW1039_3 : List (List Nat) := [[2],[1,2,10,2,1],[1,2,12,2,1],[1,0,2,1,11,1,2,0,1],[3,10],[3,4],[3,11],[3,1,0,13,0,1],[1,0,13,0,1,3],[16,3,0],[0,3,16],[8,5,0],[1,0,2,12,2,0,1],[3,12],[3,1,0,12,0,1],[3,1,2,8,2,1],[1,2,8,2,1,3],[16,10,0],[16,11,0]]
def orbits2_BlueW1039_3 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(35,64,[(35,some 0),(35,some 2),(35,some 3),(35,some 7),(35,some 8),(35,some 9),(35,some 12),(35,some 15),(35,some 16),(131,some 2),(131,some 3),(131,some 4),(131,some 11),(131,some 15),(131,some 16),(732,some 3),(732,some 15),(732,some 16),(1747,some 0),(1747,some 1),(1747,some 12),(1747,some 15),(1747,some 16),(1861,some 0),(1861,some 1),(1861,some 3),(1861,some 4),(1861,some 5),(1861,some 6),(1861,some 9),(1861,some 10),(1861,some 17),(1861,some 18),(838,some 0),(838,some 5),(838,some 6),(838,some 10),(838,some 17),(838,some 18),(1756,some 0),(1232,some 9),(1232,some 17),(636,some 7),(636,some 8),(636,some 15),(636,some 16),(627,some 7),(627,some 8),(627,some 15),(627,some 16),(1155,some 11),(140,some 15),(140,some 16),(1136,some 8),(112,some 7),(1651,some 7),(1651,some 8),(1813,some 5),(1813,some 9),(1813,some 17),(1353,some 0),(790,some 5),(790,some 10)]),
  (48,48,[(48,some 0),(48,some 4),(48,some 7),(48,some 8),(48,some 9),(48,some 17),(192,some 4),(192,some 7),(192,some 8),(192,some 9),(192,some 17),(1072,some 7),(1072,some 8),(1878,some 1),(1878,some 2),(1878,some 3),(1878,some 4),(1878,some 5),(1878,some 6),(1878,some 10),(1878,some 13),(1878,some 17),(1878,some 18),(1877,some 1),(1877,some 2),(1877,some 3),(1877,some 13),(1087,some 7),(1087,some 8),(1216,some 7),(1216,some 8),(1958,some 2),(1958,some 4),(1958,some 5),(1958,some 10),(1958,some 17),(1957,some 2),(1231,some 7),(1231,some 8),(342,some 7),(425,some 7),(422,some 7),(1370,some 8),(1366,some 7),(1369,some 7),(426,some 8),(421,some 8)]),
  (99,48,[(99,some 0),(99,some 4),(99,some 7),(99,some 8),(147,some 4),(147,some 7),(147,some 8),(1123,some 7),(1123,some 8),(1797,some 1),(1797,some 2),(1797,some 3),(1797,some 4),(1797,some 5),(1797,some 6),(1797,some 9),(1797,some 13),(1797,some 17),(774,some 1),(774,some 2),(774,some 3),(774,some 4),(774,some 5),(774,some 6),(774,some 10),(774,some 13),(774,some 18),(1171,some 7),(1171,some 8),(2037,some 4),(2037,some 5),(2037,some 9),(1014,some 4),(1014,some 5),(1014,some 10),(261,some 7),(506,some 7),(501,some 7),(1802,some 8),(265,some 8),(1801,some 7),(1286,some 8),(1529,some 8),(1526,some 8),(1290,some 7),(2042,some 8),(2041,some 7)]),
  (181,64,[(181,some 0),(181,some 1),(181,some 2),(181,some 3),(181,some 4),(181,some 5),(181,some 7),(181,some 8),(181,some 9),(181,some 12),(181,some 13),(181,some 14),(229,some 1),(229,some 2),(229,some 3),(229,some 4),(229,some 5),(229,some 7),(229,some 8),(229,some 9),(229,some 13),(229,some 17),(1205,some 3),(1205,some 5),(1205,some 8),(1205,some 9),(586,some 7),(586,some 9),(1605,some 0),(1605,some 7),(1605,some 8),(186,some 8),(2003,some 0),(2003,some 1),(2003,some 6),(2003,some 15),(2003,some 16),(2003,some 17),(2003,some 18),(1209,some 7),(1610,some 0),(1610,some 7),(1609,some 0),(1253,some 7),(1253,some 9),(538,some 8),(538,some 9),(533,some 7),(533,some 8),(234,some 7),(1920,some 1),(1920,some 6),(1920,some 16),(1258,some 7),(581,some 7),(303,some 0),(303,some 1),(303,some 4),(1557,some 8),(2012,some 0),(1907,some 18),(988,some 0),(896,some 1)]),
  (518,16,[(518,some 4),(518,some 5),(518,some 8),(518,some 10),(518,some 15),(1541,some 15),(521,some 8),(521,some 15),(1376,some 0),(1376,some 1),(1376,some 2),(1376,some 3),(1376,some 6),(1546,some 15),(1391,some 0)]),
  (1116,1,[]),
  (1187,1,[]),
  (1196,1,[])]
def children2_BlueW1039_3 : List L2NodeL4 := chunkBlueW1039_3

def words1_BlueW1039_4 : List (List Nat) := [[0],[1,0,2,0,2,1],[5,10],[5,11],[5,13],[13,5],[5,1,2,8,2,1],[1,2,8,2,1,5],[2,10,2],[16,1,0,2,1,11,1,2,0,1,12],[9,1,2,9,2,1],[5,1,2,10,2,1],[2,11,2],[2,1,11,1,2],[2,1,0,11,0,1,2],[3,8,3]]
def orbits2_BlueW1039_4 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(3,48,[(3,some 0),(3,some 2),(3,some 4),(3,some 5),(3,some 9),(12,some 4),(12,some 5),(1027,some 4),(1027,some 5),(1893,some 2),(1893,some 3),(1893,some 6),(1893,some 8),(1893,some 12),(1893,some 13),(1893,some 15),(1877,some 2),(1877,some 3),(1877,some 6),(1877,some 8),(1877,some 12),(1877,some 13),(1877,some 15),(1898,some 6),(1898,some 13),(1882,some 6),(1882,some 13),(869,some 6),(869,some 13),(853,some 6),(853,some 13),(1365,some 5),(1370,some 5),(1370,some 6),(1370,some 13),(1958,some 5),(422,some 4),(1381,some 4),(1386,some 4),(1386,some 6),(1386,some 13),(406,some 5),(1961,some 5),(425,some 4),(409,some 5),(934,some 5),(921,some 4)]),
  (54,32,[(54,some 0),(54,some 1),(54,some 4),(54,some 5),(54,some 6),(54,some 7),(54,some 13),(54,some 14),(57,some 1),(57,some 4),(57,some 5),(57,some 6),(57,some 7),(57,some 13),(57,some 14),(1078,some 4),(1078,some 5),(848,some 2),(848,some 3),(848,some 8),(848,some 11),(848,some 12),(848,some 15),(864,some 11),(864,some 15),(1221,some 13),(1221,some 14),(863,some 11),(879,some 11),(1226,some 13),(1226,some 14)]),
  (67,32,[(67,some 0),(67,some 4),(67,some 5),(67,some 6),(67,some 7),(67,some 9),(67,some 13),(67,some 14),(76,some 4),(76,some 5),(76,some 6),(76,some 7),(76,some 9),(76,some 13),(76,some 14),(1829,some 2),(1829,some 3),(1829,some 7),(1829,some 8),(1829,some 9),(1829,some 10),(1829,some 11),(1829,some 12),(1829,some 15),(1813,some 11),(176,some 13),(176,some 14),(1834,some 11),(1818,some 11),(191,some 13),(191,some 14)]),
  (118,48,[(118,some 0),(118,some 2),(118,some 4),(118,some 5),(121,some 2),(121,some 4),(121,some 5),(1142,some 4),(1142,some 5),(784,some 2),(784,some 3),(784,some 6),(784,some 8),(784,some 12),(784,some 13),(784,some 15),(800,some 2),(800,some 3),(800,some 6),(800,some 8),(800,some 12),(800,some 13),(800,some 15),(799,some 6),(799,some 13),(815,some 6),(815,some 13),(1808,some 6),(1808,some 13),(1824,some 6),(1824,some 13),(288,some 5),(303,some 5),(303,some 6),(303,some 13),(979,some 5),(1491,some 4),(272,some 4),(287,some 4),(287,some 6),(287,some 13),(1507,some 5),(988,some 5),(1500,some 4),(1516,some 5),(2003,some 5),(2028,some 4)]),
  (147,32,[(147,some 0),(147,some 1),(147,some 2),(147,some 4),(147,some 5),(147,some 13),(147,some 14),(147,some 15),(156,some 1),(156,some 4),(156,some 5),(156,some 13),(156,some 14),(1171,some 5),(1187,some 13),(1187,some 14),(1013,some 2),(1013,some 3),(1013,some 6),(1013,some 7),(1013,some 11),(592,some 4),(592,some 15),(1616,some 4),(1616,some 15),(1196,some 4),(1018,some 6),(1018,some 7),(1018,some 11),(607,some 4),(1631,some 4)]),
  (214,32,[(214,some 0),(214,some 2),(214,some 4),(214,some 5),(214,some 8),(214,some 13),(214,some 14),(214,some 15),(217,some 4),(217,some 5),(217,some 8),(217,some 13),(217,some 14),(230,some 5),(230,some 13),(230,some 14),(1920,some 2),(1920,some 3),(1920,some 6),(1920,some 7),(1920,some 9),(1920,some 11),(533,some 5),(533,some 15),(1557,some 5),(1557,some 15),(1935,some 6),(1935,some 7),(1935,some 11),(538,some 5),(1562,some 5)]),
  (326,16,[(326,some 0),(326,some 2),(326,some 3),(326,some 4),(326,some 5),(326,some 13),(329,some 4),(329,some 5),(329,some 13),(838,some 13),(841,some 13),(544,some 6),(1552,some 6),(559,some 6),(1567,some 6)]),
  (1146,1,[]),
  (1206,2,[(1206,some 0)])]
def children2_BlueW1039_4 : List L2NodeL4 := chunkBlueW1039_4

def targetBlueW1039 : Nat := 0x2a198000000001847a00000000026e44000000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L0_BlueW1039_ok :
    (0 < 2048 && 1039 < 2048 && checkStabN applyBasePrimN 0 1039 [] words0_BlueW1039 &&
     checkOrbitTreesN applyBasePrimN words0_BlueW1039
       (if false then fun u => ((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       (bm13N 0 &&& bm13N 1039) orbits1_BlueW1039 &&
     ((orbits1_BlueW1039.map fun o => (o.1, o.2.1)) == [(3, 96), (19, 128), (53, 64), (83, 64), (117, 128)])) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueW1039_0_ok :
    (3 < 2048 && checkStabN applyBasePrimN 0 1039 [3] words1_BlueW1039_0 &&
     checkOrbitTreesN applyBasePrimN words1_BlueW1039_0
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (3 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bm13N 0 &&& bm13N 1039) &&& bm13N 3) orbits2_BlueW1039_0 &&
     ((orbits2_BlueW1039_0.map fun o => (o.1, o.2.1)) == (children2_BlueW1039_0.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueW1039_1_ok :
    (19 < 2048 && checkStabN applyBasePrimN 0 1039 [19] words1_BlueW1039_1 &&
     checkOrbitTreesN applyBasePrimN words1_BlueW1039_1
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (19 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bm13N 0 &&& bm13N 1039) &&& bm13N 19) orbits2_BlueW1039_1 &&
     ((orbits2_BlueW1039_1.map fun o => (o.1, o.2.1)) == (children2_BlueW1039_1.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueW1039_2_ok :
    (53 < 2048 && checkStabN applyBasePrimN 0 1039 [53] words1_BlueW1039_2 &&
     checkOrbitTreesN applyBasePrimN words1_BlueW1039_2
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (53 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bm13N 0 &&& bm13N 1039) &&& bm13N 53) orbits2_BlueW1039_2 &&
     ((orbits2_BlueW1039_2.map fun o => (o.1, o.2.1)) == (children2_BlueW1039_2.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueW1039_3_ok :
    (83 < 2048 && checkStabN applyBasePrimN 0 1039 [83] words1_BlueW1039_3 &&
     checkOrbitTreesN applyBasePrimN words1_BlueW1039_3
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (83 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bm13N 0 &&& bm13N 1039) &&& bm13N 83) orbits2_BlueW1039_3 &&
     ((orbits2_BlueW1039_3.map fun o => (o.1, o.2.1)) == (children2_BlueW1039_3.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueW1039_4_ok :
    (117 < 2048 && checkStabN applyBasePrimN 0 1039 [117] words1_BlueW1039_4 &&
     checkOrbitTreesN applyBasePrimN words1_BlueW1039_4
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (1039 &&& 1023))) ||| (1 <<< cidOfN (117 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bm13N 0 &&& bm13N 1039) &&& bm13N 117) orbits2_BlueW1039_4 &&
     ((orbits2_BlueW1039_4.map fun o => (o.1, o.2.1)) == (children2_BlueW1039_4.map fun c => (c.r2, c.m2)))) = true := by
  rfl

theorem target_BlueW1039_eq :
    96 * (targetBlueW1039_0) + 128 * (targetBlueW1039_1) + 64 * (targetBlueW1039_2) + 64 * (targetBlueW1039_3) + 128 * (targetBlueW1039_4) = targetBlueW1039 := by
  rfl

end RamseyK7
