import RamseyK7.KernelCore
import RamseyK7.CertBlueFC0
import RamseyK7.CertBlueFC1
import RamseyK7.CertBlueFC2
import RamseyK7.CertBlueFC3
import RamseyK7.CertBlueFC4
import RamseyK7.CertBlueFC5
import RamseyK7.CertBlueFC6
import RamseyK7.CertBlueFC7
import RamseyK7.CertBlueFC8
import RamseyK7.CertBlueFC9

namespace RamseyK7

set_option maxRecDepth 200000
set_option maxHeartbeats 32000000

def words0_BlueF : List (List Nat) := [[0],[1],[2],[3],[8],[9],[4],[5],[6],[10,2,10],[10,13,10],[11,0,11],[11,13,11],[12,13,12],[13,10,13],[13,11,13],[13,12,13],[13,3,9,10],[13,4,9,11],[13,0,4,9,10],[10,9,4,0,13],[10,9,11,9,10],[10,9,12,9,10],[10,11,9,11,10],[13,0,13,11,10],[10,11,13,0,13],[10,12,9,12,10],[13,5,9,1,11],[11,1,9,5,13],[14,9,10]]
def orbits1_BlueF : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(512,48,[(512,some 5),(512,some 10),(512,some 12),(512,some 13),(512,some 21),(512,some 22),(512,some 24),(512,some 27),(512,some 29),(1877,some 4),(1877,some 8),(1877,some 22),(1877,some 29),(854,some 4),(854,some 7),(854,some 8),(854,some 29),(857,some 8),(857,some 13),(857,some 28),(857,some 29),(937,some 0),(937,some 6),(937,some 29),(1882,some 8),(1882,some 27),(1882,some 29),(1962,some 29),(527,some 29),(869,some 13),(869,some 29),(597,some 4),(597,some 8),(874,some 13),(767,some 29),(1897,some 29),(1894,some 29),(1942,some 29),(598,some 4),(598,some 7),(598,some 8),(1945,some 29),(752,some 29),(601,some 8),(601,some 13),(934,some 29),(922,some 29)]),
  (513,256,[(513,some 0),(513,some 3),(513,some 4),(513,some 5),(513,some 11),(513,some 12),(513,some 13),(513,some 14),(513,some 15),(513,some 16),(513,some 17),(513,some 19),(513,some 20),(513,some 24),(513,some 27),(513,some 29),(1540,some 1),(1540,some 4),(1540,some 5),(1540,some 18),(1540,some 27),(1540,some 28),(1540,some 29),(514,some 4),(514,some 5),(514,some 11),(514,some 29),(574,some 2),(574,some 5),(574,some 10),(574,some 11),(574,some 14),(574,some 20),(574,some 22),(574,some 23),(574,some 24),(574,some 26),(574,some 29),(1876,some 29),(516,some 1),(516,some 29),(1880,some 8),(1880,some 13),(1880,some 16),(1880,some 22),(1880,some 26),(1880,some 28),(1880,some 29),(1960,some 0),(1960,some 6),(1960,some 11),(1960,some 18),(1960,some 19),(1960,some 24),(1960,some 25),(1960,some 27),(1960,some 29),(1537,some 29),(856,some 29),(936,some 19),(936,some 29),(852,some 29),(1874,some 1),(1874,some 8),(1874,some 22),(1874,some 28),(1874,some 29),(1544,some 1),(1544,some 4),(1544,some 29),(850,some 1),(850,some 8),(850,some 22),(850,some 28),(850,some 29),(868,some 0),(868,some 11),(868,some 13),(868,some 16),(868,some 24),(868,some 26),(868,some 29),(596,some 7),(596,some 8),(596,some 14),(596,some 19),(596,some 20),(596,some 24),(1552,some 2),(1552,some 4),(1552,some 9),(1552,some 12),(1552,some 21),(1552,some 29),(1595,some 2),(1595,some 22),(1595,some 29),(849,some 27),(1873,some 8),(1873,some 28),(1861,some 2),(1861,some 8),(1861,some 9),(1861,some 13),(1861,some 16),(1861,some 29),(837,some 8),(837,some 29),(1617,some 7),(1617,some 8),(1617,some 13),(1617,some 16),(1617,some 27),(1617,some 28),(573,some 29),(770,some 4),(718,some 11),(718,some 29),(1598,some 29),(571,some 1),(571,some 29),(1896,some 29),(1890,some 1),(1890,some 29),(916,some 24),(916,some 25),(916,some 29),(866,some 29),(830,some 14),(830,some 20),(830,some 24),(528,some 29),(593,some 7),(593,some 8),(593,some 27),(593,some 28),(1944,some 29),(753,some 29),(1777,some 29),(1778,some 29),(754,some 29),(600,some 8),(600,some 13),(600,some 16),(1954,some 1),(1954,some 28),(1954,some 29),(930,some 1),(930,some 28),(930,some 29),(929,some 1),(929,some 29),(1780,some 1),(1780,some 27),(1780,some 29),(756,some 1),(756,some 29),(920,some 29),(680,some 24),(680,some 27),(1862,some 2),(1862,some 8),(1862,some 9),(1862,some 29),(914,some 27),(914,some 29),(1567,some 2),(1567,some 9),(1567,some 29),(1618,some 8),(1618,some 28),(1568,some 2),(1568,some 9),(838,some 8),(838,some 29),(1938,some 27),(1938,some 29),(543,some 29),(594,some 8),(594,some 28),(1742,some 29),(1600,some 12),(1600,some 15),(1600,some 21),(1600,some 27),(1600,some 29),(1583,some 2),(1583,some 9),(1583,some 29),(576,some 21),(576,some 27),(576,some 29),(1605,some 8),(1605,some 13),(1605,some 16),(1739,some 29),(1813,some 4),(1813,some 13),(1813,some 16),(1813,some 29),(901,some 29),(789,some 4),(789,some 29),(1808,some 4),(1633,some 22),(1681,some 28),(1016,some 27),(800,some 2),(800,some 9),(800,some 13),(800,some 16),(800,some 22),(1609,some 2),(1609,some 9),(1609,some 22),(1824,some 22),(585,some 22),(1747,some 2),(1747,some 9),(1747,some 29),(1698,some 28),(723,some 29),(674,some 28),(905,some 2),(905,some 9),(1756,some 2),(1756,some 9),(1814,some 7),(1814,some 29),(902,some 9),(790,some 29),(739,some 2),(739,some 9),(1615,some 29),(591,some 29),(1823,some 2),(1823,some 9),(1829,some 29),(1557,some 4),(1557,some 13),(1557,some 16),(1679,some 29),(655,some 29),(805,some 29),(533,some 4),(2012,some 2),(2012,some 9),(896,some 13),(896,some 16),(1561,some 4),(1561,some 22),(1561,some 26),(537,some 4),(2003,some 2),(2003,some 9)]),
  (517,192,[(517,some 1),(517,some 3),(517,some 5),(517,some 6),(517,some 14),(517,some 17),(517,some 21),(517,some 22),(517,some 27),(517,some 29),(529,some 0),(529,some 2),(529,some 3),(529,some 5),(529,some 7),(529,some 9),(529,some 11),(529,some 12),(529,some 14),(529,some 15),(529,some 19),(529,some 20),(529,some 22),(529,some 24),(529,some 27),(529,some 29),(518,some 4),(518,some 6),(518,some 12),(518,some 13),(518,some 27),(518,some 28),(518,some 29),(1872,some 4),(1872,some 7),(1872,some 8),(1872,some 12),(1872,some 13),(1872,some 16),(1872,some 22),(1872,some 27),(1872,some 29),(521,some 13),(521,some 16),(521,some 29),(1541,some 29),(848,some 4),(848,some 8),(848,some 21),(848,some 22),(848,some 29),(1887,some 1),(1887,some 8),(1887,some 13),(1887,some 16),(1887,some 22),(1887,some 28),(1887,some 29),(1967,some 27),(1967,some 28),(1967,some 29),(836,some 0),(836,some 2),(836,some 8),(836,some 9),(836,some 11),(836,some 13),(836,some 16),(836,some 22),(836,some 25),(836,some 29),(592,some 4),(592,some 7),(592,some 8),(592,some 13),(592,some 14),(592,some 15),(592,some 16),(592,some 24),(592,some 27),(592,some 28),(1556,some 2),(1556,some 7),(1556,some 13),(1556,some 22),(577,some 3),(577,some 4),(577,some 8),(577,some 12),(577,some 15),(577,some 19),(577,some 20),(577,some 22),(577,some 25),(577,some 27),(530,some 9),(530,some 13),(1860,some 4),(1860,some 8),(1860,some 22),(1860,some 29),(545,some 9),(545,some 10),(545,some 11),(545,some 13),(545,some 16),(545,some 20),(545,some 24),(1601,some 4),(1601,some 22),(1601,some 27),(532,some 13),(532,some 22),(1858,some 8),(1858,some 13),(1560,some 7),(1979,some 6),(1979,some 20),(1979,some 24),(1979,some 25),(1979,some 29),(834,some 8),(864,some 29),(580,some 4),(580,some 8),(580,some 13),(580,some 16),(1542,some 27),(863,some 8),(863,some 22),(863,some 29),(943,some 27),(943,some 29),(546,some 2),(546,some 9),(546,some 11),(546,some 19),(546,some 24),(546,some 29),(774,some 13),(774,some 15),(774,some 16),(774,some 27),(1936,some 28),(761,some 27),(1569,some 29),(928,some 29),(1952,some 29),(777,some 13),(777,some 16),(1616,some 4),(1616,some 8),(1911,some 2),(1911,some 9),(1911,some 29),(1951,some 29),(1782,some 29),(758,some 29),(891,some 2),(891,some 9),(891,some 29),(778,some 27),(1758,some 0),(1758,some 11),(1758,some 29),(951,some 2),(951,some 9),(951,some 29),(1018,some 27),(1857,some 8),(788,some 13),(788,some 22),(900,some 11),(900,some 24),(900,some 25),(900,some 29),(1812,some 13),(1812,some 22),(656,some 28),(2041,some 27),(801,some 13),(801,some 16),(801,some 20),(801,some 24),(1604,some 22),(638,some 10),(1816,some 7),(786,some 13),(1003,some 25),(1006,some 27),(644,some 21)]),
  (853,48,[(853,some 3),(853,some 4),(853,some 5),(853,some 6),(853,some 7),(853,some 8),(853,some 21),(853,some 22),(853,some 29),(1878,some 4),(1878,some 6),(1878,some 7),(1878,some 8),(1878,some 29),(1898,some 2),(1898,some 8),(1898,some 10),(1898,some 12),(1898,some 13),(1898,some 29),(1536,some 13),(1536,some 29),(1881,some 8),(1881,some 13),(1881,some 29),(1893,some 8),(1893,some 13),(1893,some 29),(1941,some 29),(1551,some 13),(1551,some 29),(1791,some 29),(1792,some 13),(1792,some 24),(873,some 29),(870,some 29),(918,some 29),(1622,some 4),(1622,some 7),(1622,some 8),(1622,some 13),(1946,some 29),(921,some 29),(1776,some 29),(1625,some 8),(1625,some 13),(1958,some 29)]),
  (1039,12,[(1039,some 1),(1039,some 29),(1075,some 0),(1075,some 2),(1075,some 29),(1084,some 2),(1084,some 29),(1219,some 29),(1228,some 1),(1228,some 29),(1264,some 29)]),
  (1279,2,[(1279,some 29)])]

def words1_BlueF_0 : List (List Nat) := [[0],[1],[2],[3],[8],[4],[5],[6],[10,2,10],[11,0,11],[10,11,10,11],[10,12,10,12],[10,13,10,13,10,13],[9,10,9,3,13],[9,11,9,4,13],[10,13,10,13,0,4,9,10],[10,9,4,0,13,10,13,10]]
def orbits2_BlueF_0 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(768,1,[]),
  (769,64,[(769,some 0),(769,some 3),(769,some 4),(769,some 9),(769,some 10),(769,some 13),(769,some 16),(772,some 1),(772,some 4),(772,some 14),(1794,some 4),(1854,some 2),(1854,some 5),(1854,some 9),(1854,some 13),(1854,some 16),(1796,some 1),(776,some 1),(784,some 2),(784,some 4),(784,some 8),(827,some 2),(827,some 14),(1800,some 1),(829,some 2),(1998,some 1),(1998,some 4),(1998,some 5),(1998,some 9),(1998,some 13),(1998,some 16),(1851,some 1),(823,some 1),(800,some 2),(800,some 8),(815,some 2),(815,some 8),(971,some 1),(971,some 4),(971,some 14),(1847,some 1),(2034,some 0),(2034,some 5),(2034,some 9),(2034,some 13),(1009,some 9),(1995,some 1),(967,some 1),(799,some 2),(799,some 8),(911,some 1),(1935,some 1),(995,some 0),(995,some 4),(995,some 15),(1991,some 1),(2036,some 1),(979,some 2),(979,some 8),(947,some 0),(947,some 15),(988,some 2),(988,some 8)]),
  (773,96,[(773,some 1),(773,some 3),(773,some 5),(773,some 12),(773,some 13),(773,some 14),(785,some 0),(785,some 2),(785,some 3),(785,some 6),(785,some 8),(785,some 9),(785,some 10),(785,some 13),(785,some 16),(1798,some 5),(1798,some 14),(777,some 1),(788,some 2),(788,some 6),(788,some 8),(788,some 14),(833,some 3),(833,some 4),(833,some 7),(833,some 16),(1810,some 6),(1810,some 8),(1825,some 8),(1825,some 9),(1825,some 13),(1825,some 16),(1857,some 4),(1857,some 16),(801,some 16),(836,some 1),(836,some 4),(836,some 7),(804,some 8),(1860,some 1),(1860,some 4),(1858,some 4),(1858,some 7),(1918,some 2),(1918,some 7),(1918,some 8),(1918,some 16),(1921,some 16),(1864,some 1),(802,some 8),(834,some 4),(897,some 4),(897,some 16),(894,some 16),(840,some 1),(848,some 4),(848,some 7),(891,some 2),(891,some 7),(891,some 8),(1924,some 1),(1924,some 4),(1872,some 4),(893,some 2),(893,some 7),(893,some 8),(2014,some 1),(2014,some 6),(2014,some 16),(958,some 8),(958,some 16),(990,some 1),(990,some 16),(1911,some 1),(1928,some 1),(1922,some 4),(1982,some 16),(904,some 1),(887,some 1),(879,some 2),(879,some 7),(987,some 1),(987,some 6),(955,some 8),(2011,some 1),(1936,some 4),(1903,some 2),(989,some 1),(989,some 6),(1981,some 8),(2013,some 1),(2038,some 0),(2038,some 5),(2038,some 14),(1014,some 0)]),
  (783,6,[(783,some 1),(819,some 0),(819,some 2),(828,some 2),(972,some 1)]),
  (789,64,[(789,some 2),(789,some 3),(789,some 4),(789,some 5),(789,some 6),(789,some 8),(789,some 11),(789,some 13),(789,some 14),(837,some 1),(837,some 3),(837,some 5),(837,some 7),(1814,some 4),(1814,some 5),(1814,some 6),(1814,some 8),(1814,some 14),(1834,some 2),(1834,some 7),(1834,some 8),(1834,some 13),(1834,some 14),(1817,some 8),(1829,some 7),(1829,some 8),(1861,some 1),(849,some 0),(849,some 3),(849,some 6),(849,some 7),(849,some 9),(849,some 16),(1862,some 5),(1862,some 7),(1865,some 7),(809,some 8),(794,some 8),(806,some 8),(838,some 1),(1930,some 1),(906,some 1),(841,some 1),(901,some 1),(1873,some 16),(1876,some 6),(1876,some 7),(1874,some 6),(1874,some 7),(1889,some 7),(1889,some 9),(1889,some 16),(1937,some 9),(1937,some 16),(1929,some 1),(1866,some 1),(1926,some 1),(1954,some 0),(1954,some 9),(1954,some 16),(930,some 16),(865,some 16),(913,some 16)]),
  (853,16,[(853,some 3),(853,some 4),(853,some 5),(853,some 6),(853,some 7),(1878,some 4),(1878,some 5),(1878,some 6),(1878,some 7),(1898,some 2),(1898,some 7),(1881,some 7),(1893,some 7),(873,some 7),(870,some 7)]),
  (854,16,[(854,some 0),(854,some 3),(854,some 4),(854,some 5),(854,some 6),(854,some 7),(857,some 1),(857,some 7),(1877,some 4),(1877,some 7),(1897,some 7),(1882,some 7),(1894,some 7),(869,some 7),(874,some 7)]),
  (1023,1,[]),
  (1039,6,[(1039,some 1),(1075,some 0),(1075,some 2),(1084,some 2),(1228,some 1)]),
  (1279,1,[]),
  (1295,6,[(1295,some 1),(1331,some 0),(1331,some 2),(1340,some 2),(1484,some 1)]),
  (1535,1,[]),
  (1551,6,[(1551,some 1),(1587,some 0),(1587,some 2),(1596,some 2),(1740,some 1)]),
  (1791,1,[]),
  (1792,1,[]),
  (1807,6,[(1807,some 1),(1843,some 0),(1843,some 2),(1852,some 2),(1996,some 1)]),
  (2047,1,[])]
def children2_BlueF_0 : List L2NodeL4 := chunkBlueF_0 ++ chunkBlueF_1

def words1_BlueF_1 : List (List Nat) := [[1],[2],[4],[10,13,10],[5],[6],[10,2,10],[11,12,11,12],[10,11,9,11,10],[10,12,9,12,10],[13,10,13,10,11,10,11],[13,10,13,10,12,10,12],[10,9,3,13,11,9,4,13],[13,4,9,11,13,3,9,10],[13,11,4,9,11],[13,10,13,10,9,12,9,10],[10,9,12,9,10,13,10,13],[10,9,3,13,11,1,9,5,13],[13,5,9,1,11,13,3,9,10],[0,12,13,12,0]]
def orbits2_BlueF_1 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(514,24,[(514,some 2),(514,some 3),(514,some 8),(514,some 9),(514,some 12),(514,some 13),(514,some 15),(514,some 18),(514,some 19),(1538,some 18),(1538,some 19),(852,some 5),(852,some 19),(1880,some 4),(1880,some 5),(1880,some 16),(1880,some 17),(1960,some 18),(1876,some 5),(856,some 4),(856,some 17),(868,some 9),(868,some 16)]),
  (518,48,[(518,some 0),(518,some 2),(518,some 3),(518,some 4),(518,some 10),(518,some 14),(518,some 16),(518,some 17),(518,some 18),(518,some 19),(530,some 1),(530,some 2),(530,some 4),(530,some 6),(530,some 8),(530,some 13),(530,some 16),(530,some 18),(522,some 9),(522,some 15),(848,some 5),(848,some 9),(1872,some 4),(1872,some 5),(1872,some 18),(1872,some 19),(762,some 18),(1860,some 1),(1860,some 5),(1860,some 6),(1860,some 15),(836,some 5),(928,some 0),(578,some 5),(578,some 8),(578,some 13),(578,some 16),(578,some 18),(546,some 6),(546,some 9),(1602,some 16),(1602,some 18),(1786,some 18),(734,some 1),(734,some 6),(904,some 1),(904,some 6)]),
  (527,12,[(527,some 0),(527,some 3),(527,some 8),(527,some 9),(527,some 17),(527,some 19),(563,some 1),(563,some 8),(563,some 9),(563,some 19),(857,some 19)]),
  (534,48,[(534,some 1),(534,some 2),(534,some 3),(534,some 4),(534,some 5),(534,some 6),(534,some 9),(534,some 10),(534,some 14),(534,some 15),(582,some 0),(582,some 2),(582,some 3),(582,some 5),(582,some 9),(582,some 11),(582,some 15),(582,some 17),(538,some 4),(538,some 6),(538,some 17),(832,some 5),(550,some 6),(550,some 7),(550,some 8),(550,some 14),(550,some 19),(1606,some 0),(1606,some 17),(594,some 4),(594,some 5),(594,some 8),(594,some 9),(594,some 13),(594,some 15),(594,some 18),(594,some 19),(586,some 5),(586,some 17),(784,some 4),(646,some 8),(646,some 17),(646,some 18),(1004,some 17),(2028,some 4),(554,some 6),(1618,some 19)]),
  (543,48,[(543,some 0),(543,some 1),(543,some 3),(543,some 4),(543,some 6),(543,some 7),(543,some 8),(543,some 11),(543,some 16),(543,some 17),(543,some 18),(567,some 1),(567,some 3),(567,some 10),(567,some 14),(567,some 16),(567,some 19),(591,some 0),(591,some 3),(591,some 5),(591,some 8),(591,some 10),(591,some 13),(591,some 16),(591,some 17),(841,some 5),(841,some 15),(559,some 2),(559,some 6),(559,some 9),(559,some 15),(559,some 16),(559,some 19),(1615,some 0),(1615,some 16),(1615,some 17),(1567,some 0),(1567,some 8),(1567,some 18),(739,some 17),(711,some 14),(865,some 5),(1889,some 5),(1889,some 19),(627,some 6),(627,some 8),(627,some 13)]),
  (598,12,[(598,some 2),(598,some 3),(598,some 4),(598,some 5),(598,some 16),(598,some 19),(602,some 4),(602,some 5),(602,some 15),(602,some 17),(614,some 9)]),
  (607,48,[(607,some 0),(607,some 3),(607,some 4),(607,some 5),(607,some 8),(607,some 9),(607,some 10),(607,some 13),(607,some 14),(607,some 15),(607,some 17),(607,some 18),(607,some 19),(631,some 1),(631,some 2),(631,some 3),(631,some 5),(631,some 6),(631,some 7),(631,some 9),(631,some 11),(631,some 15),(777,some 19),(623,some 2),(671,some 2),(671,some 17),(773,some 0),(773,some 15),(773,some 16),(1013,some 18),(1659,some 1),(1659,some 5),(1659,some 6),(1809,some 1),(1809,some 6),(1809,some 16),(1809,some 19),(727,some 3),(727,some 4),(727,some 9),(727,some 10),(695,some 6),(1751,some 9),(1005,some 1),(1005,some 6),(1755,some 4),(1723,some 6)]),
  (769,1,[]),
  (829,3,[(829,some 1),(973,some 0)]),
  (853,12,[(853,some 2),(853,some 4),(853,some 5),(853,some 8),(853,some 9),(853,some 15),(1881,some 4),(1881,some 5),(1881,some 16),(1881,some 18),(1893,some 19)]),
  (1084,3,[(1084,some 1),(1228,some 0)]),
  (1340,3,[(1340,some 1),(1484,some 0)]),
  (1597,3,[(1597,some 1),(1741,some 0)]),
  (1622,12,[(1622,some 2),(1622,some 3),(1622,some 4),(1622,some 5),(1622,some 16),(1622,some 19),(1626,some 4),(1626,some 5),(1626,some 15),(1626,some 17),(1638,some 9)]),
  (1793,1,[]),
  (1853,3,[(1853,some 1),(1997,some 0)])]
def children2_BlueF_1 : List L2NodeL4 := chunkBlueF_2 ++ chunkBlueF_3

def words1_BlueF_2 : List (List Nat) := [[0],[2],[8],[5],[10,13,10],[1,14,9,2,10,0,1],[1,0,10,2,10,14,9,10,1],[6],[10,2,10],[11,0,11],[11,13,11],[12,13,12],[10,11,10,11],[13,0,13,11,10],[10,11,13,0,13],[13,10,11,13],[13,11,10,13],[13,10,12,13],[13,12,10,13]]
def orbits2_BlueF_2 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(514,64,[(514,some 0),(514,some 2),(514,some 3),(514,some 4),(514,some 5),(514,some 6),(514,some 9),(514,some 13),(514,some 14),(514,some 15),(1544,some 2),(1544,some 5),(1544,some 11),(1544,some 17),(573,some 1),(573,some 5),(573,some 6),(573,some 9),(573,some 10),(573,some 11),(573,some 12),(573,some 13),(573,some 14),(573,some 15),(573,some 17),(852,some 5),(852,some 6),(800,some 1),(800,some 2),(800,some 11),(800,some 17),(1824,some 2),(849,some 5),(849,some 7),(849,some 11),(849,some 18),(1873,some 5),(1873,some 7),(1591,some 1),(1591,some 5),(1920,some 11),(1920,some 18),(1953,some 0),(1953,some 5),(1953,some 9),(1953,some 13),(1953,some 14),(929,some 5),(717,some 9),(717,some 12),(1670,some 1),(1670,some 7),(1670,some 11),(1670,some 18),(646,some 7),(1940,some 5),(1940,some 6),(865,some 5),(1889,some 5),(832,some 10),(760,some 5),(1784,some 5),(1856,some 10)]),
  (518,24,[(518,some 0),(518,some 2),(518,some 4),(518,some 5),(518,some 10),(518,some 11),(518,some 17),(521,some 2),(521,some 5),(521,some 11),(521,some 17),(1542,some 4),(1542,some 5),(1542,some 10),(1542,some 11),(1542,some 17),(848,some 2),(848,some 7),(1888,some 7),(863,some 7),(761,some 5),(1545,some 17),(758,some 5)]),
  (530,64,[(530,some 0),(530,some 1),(530,some 2),(530,some 3),(530,some 4),(530,some 5),(530,some 8),(530,some 9),(530,some 11),(530,some 13),(530,some 14),(530,some 15),(530,some 17),(1560,some 1),(1560,some 3),(1560,some 5),(1560,some 8),(578,some 2),(578,some 4),(578,some 5),(578,some 7),(578,some 11),(578,some 13),(578,some 14),(578,some 16),(578,some 17),(1554,some 3),(1554,some 5),(1554,some 11),(1554,some 17),(546,some 5),(546,some 8),(546,some 9),(546,some 10),(546,some 13),(546,some 14),(546,some 15),(836,some 7),(801,some 0),(801,some 1),(801,some 11),(801,some 13),(801,some 15),(801,some 17),(1602,some 11),(1602,some 17),(955,some 0),(955,some 5),(955,some 9),(955,some 13),(955,some 14),(1860,some 7),(749,some 3),(1608,some 7),(1576,some 5),(1921,some 14),(1921,some 16),(642,some 10),(642,some 14),(642,some 16),(1003,some 0),(1003,some 13),(1003,some 14)]),
  (563,24,[(563,some 0),(563,some 1),(563,some 4),(563,some 5),(563,some 10),(563,some 11),(563,some 17),(572,some 5),(572,some 11),(707,some 5),(869,some 2),(869,some 3),(869,some 5),(869,some 7),(614,some 2),(614,some 7),(874,some 7),(922,some 5),(716,some 5),(1882,some 5),(1877,some 5),(598,some 10),(598,some 11)]),
  (594,64,[(594,some 0),(594,some 2),(594,some 3),(594,some 4),(594,some 5),(594,some 7),(594,some 9),(594,some 13),(594,some 14),(594,some 16),(600,some 3),(600,some 5),(600,some 6),(600,some 7),(600,some 11),(600,some 18),(1618,some 3),(1618,some 5),(1618,some 7),(610,some 5),(610,some 7),(610,some 9),(610,some 10),(610,some 11),(610,some 13),(610,some 14),(610,some 16),(610,some 18),(772,some 5),(1829,some 2),(1829,some 10),(1829,some 13),(1829,some 17),(658,some 9),(658,some 13),(658,some 14),(769,some 5),(769,some 6),(769,some 11),(769,some 17),(1796,some 5),(616,some 5),(616,some 6),(901,some 10),(901,some 13),(1925,some 10),(1925,some 13),(1009,some 0),(1009,some 5),(1009,some 6),(1009,some 9),(1009,some 13),(805,some 2),(805,some 10),(805,some 13),(1651,some 7),(1995,some 5),(830,some 5),(830,some 6),(827,some 5),(971,some 5),(974,some 5),(974,some 6)]),
  (773,1,[]),
  (778,2,[(778,some 5)]),
  (853,24,[(853,some 2),(853,some 3),(853,some 5),(853,some 7),(1898,some 1),(1898,some 3),(1898,some 4),(1898,some 5),(1898,some 7),(1898,some 10),(1898,some 11),(1893,some 5),(1893,some 7),(1893,some 11),(1792,some 10),(1792,some 11),(1792,some 13),(1792,some 17),(858,some 5),(1596,some 5),(1702,some 2),(1702,some 7),(1731,some 5)]),
  (1018,1,[]),
  (1039,2,[(1039,some 5)]),
  (1264,2,[(1264,some 5)]),
  (1279,2,[(1279,some 5)]),
  (1546,2,[(1546,some 5)]),
  (1786,1,[]),
  (1797,1,[]),
  (1802,2,[(1802,some 5)]),
  (2042,1,[])]
def children2_BlueF_2 : List L2NodeL4 := chunkBlueF_4 ++ chunkBlueF_5

def words1_BlueF_3 : List (List Nat) := [[0],[1],[2],[10,2,10],[10,13,10],[12,13,12],[11,0,11],[11,13,11],[13,10,13],[13,11,13],[13,12,13],[13,0,13,11,10],[10,11,13,0,13],[9,13,0,4,9,10],[4,10,9,4,0,13]]
def orbits2_BlueF_3 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(512,16,[(512,some 4),(512,some 5),(512,some 7),(512,some 11),(854,some 5),(937,some 0),(937,some 7),(857,some 1),(527,some 1),(934,some 1),(752,some 1),(869,some 2),(869,some 7),(869,some 11),(563,some 2)]),
  (513,64,[(513,some 0),(513,some 5),(513,some 6),(513,some 7),(513,some 8),(513,some 9),(513,some 10),(513,some 11),(513,some 12),(1540,some 1),(1960,some 0),(1960,some 6),(1960,some 7),(1960,some 9),(1960,some 11),(1960,some 12),(516,some 1),(1880,some 1),(856,some 1),(850,some 1),(1874,some 1),(1552,some 2),(1552,some 3),(1552,some 7),(1552,some 11),(1954,some 1),(930,some 1),(753,some 1),(1777,some 1),(1780,some 1),(756,some 1),(528,some 7),(528,some 11),(1892,some 0),(1892,some 2),(1892,some 6),(1892,some 7),(1892,some 9),(1892,some 11),(1892,some 12),(868,some 2),(838,some 2),(838,some 3),(1600,some 7),(1600,some 9),(1600,some 11),(576,some 11),(1930,some 2),(1930,some 3),(1930,some 7),(1930,some 11),(906,some 7),(906,some 11),(717,some 0),(717,some 6),(717,some 11),(717,some 12),(1756,some 2),(1756,some 3),(1817,some 1),(793,some 1),(1615,some 1),(591,some 1)]),
  (517,96,[(517,some 1),(517,some 8),(529,some 0),(529,some 2),(529,some 3),(529,some 6),(529,some 7),(529,some 8),(529,some 9),(529,some 11),(529,some 12),(1556,some 2),(1556,some 3),(1556,some 5),(577,some 7),(577,some 9),(577,some 11),(577,some 12),(532,some 5),(1864,some 1),(840,some 1),(834,some 5),(1858,some 5),(1604,some 1),(1604,some 5),(1604,some 10),(580,some 1),(1981,some 0),(1981,some 6),(1981,some 11),(1981,some 12),(1816,some 1),(792,some 1),(786,some 1),(786,some 5),(786,some 10),(1810,some 1),(1888,some 2),(864,some 2),(1616,some 5),(1616,some 7),(1616,some 9),(1616,some 10),(1616,some 11),(2029,some 0),(2029,some 6),(2029,some 11),(2029,some 12),(592,some 11),(1975,some 1),(951,some 1),(750,some 1),(1774,some 1),(1828,some 0),(1828,some 2),(1828,some 3),(1828,some 6),(1828,some 7),(1828,some 9),(1828,some 11),(1828,some 12),(774,some 5),(774,some 10),(2041,some 0),(2041,some 7),(2041,some 9),(1017,some 0),(999,some 1),(2023,some 1),(1951,some 2),(927,some 2),(801,some 2),(801,some 3),(801,some 5),(801,some 10),(1924,some 7),(1924,some 9),(1924,some 11),(1924,some 12),(1655,some 5),(1655,some 10),(987,some 2),(987,some 3),(987,some 7),(987,some 9),(897,some 5),(1921,some 5),(733,some 1),(1757,some 1),(1751,some 5),(727,some 5),(891,some 7),(891,some 9),(1570,some 1),(546,some 1)]),
  (533,64,[(533,some 2),(533,some 3),(533,some 5),(533,some 8),(533,some 10),(581,some 1),(581,some 5),(581,some 10),(1605,some 1),(1980,some 0),(1980,some 14),(593,some 0),(593,some 5),(593,some 6),(593,some 7),(593,some 9),(593,some 10),(593,some 11),(593,some 12),(2028,some 0),(2028,some 13),(1971,some 1),(1971,some 5),(1971,some 10),(947,some 1),(2040,some 0),(2040,some 6),(2040,some 7),(2040,some 9),(2040,some 11),(2040,some 12),(1800,some 1),(776,some 1),(2019,some 1),(2019,some 5),(2019,some 10),(995,some 1),(1935,some 2),(1935,some 3),(1935,some 5),(1935,some 10),(1010,some 1),(2034,some 1),(673,some 1),(1697,some 1),(1700,some 1),(676,some 1),(1824,some 2),(1824,some 3),(1995,some 2),(1995,some 5),(1995,some 7),(1995,some 9),(1995,some 10),(971,some 2),(1839,some 5),(1839,some 10),(550,some 0),(550,some 13),(974,some 2),(1998,some 2),(1688,some 2),(664,some 2)]),
  (597,1,[]),
  (602,6,[(602,some 1),(614,some 0),(614,some 2),(617,some 2),(665,some 1)]),
  (682,1,[]),
  (1039,6,[(1039,some 1),(1075,some 0),(1075,some 2),(1084,some 2),(1228,some 1)]),
  (1279,1,[]),
  (1295,6,[(1295,some 1),(1331,some 0),(1331,some 2),(1340,some 2),(1484,some 1)]),
  (1535,1,[]),
  (1536,16,[(1536,some 4),(1536,some 5),(1536,some 7),(1536,some 11),(1878,some 5),(1961,some 0),(1961,some 7),(1881,some 1),(1551,some 1),(1958,some 1),(1776,some 1),(1893,some 2),(1893,some 7),(1893,some 11),(1587,some 2)]),
  (1621,1,[]),
  (1626,6,[(1626,some 1),(1638,some 0),(1638,some 2),(1641,some 2),(1689,some 1)]),
  (1706,1,[]),
  (1882,6,[(1882,some 1),(1894,some 0),(1894,some 2),(1897,some 2),(1945,some 1)]),
  (1962,1,[])]
def children2_BlueF_3 : List L2NodeL4 := chunkBlueF_6 ++ chunkBlueF_7

def words1_BlueF_4 : List (List Nat) := [[0],[2],[3],[8],[9],[4],[5],[6],[10,2,10],[10,13,10],[11,13,11],[12,13,12],[13,10,13],[13,11,13],[13,12,13],[10,12,10,12],[10,9,3,13],[13,3,9,10]]
def orbits2_BlueF_4 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(512,24,[(512,some 4),(512,some 9),(512,some 10),(512,some 11),(1877,some 3),(1877,some 6),(1877,some 7),(854,some 3),(854,some 5),(854,some 6),(854,some 7),(854,some 10),(854,some 11),(857,some 7),(857,some 11),(937,some 0),(937,some 2),(937,some 5),(874,some 1),(874,some 9),(874,some 10),(874,some 11),(869,some 11)]),
  (517,32,[(517,some 2),(517,some 4),(517,some 5),(517,some 12),(517,some 17),(518,some 3),(518,some 5),(518,some 10),(518,some 11),(518,some 13),(518,some 14),(1872,some 3),(1872,some 6),(1872,some 7),(1872,some 10),(1872,some 11),(1872,some 14),(521,some 11),(521,some 14),(848,some 3),(848,some 6),(848,some 7),(1542,some 5),(863,some 7),(863,some 11),(863,some 14),(943,some 4),(943,some 16),(1887,some 7),(1785,some 5),(761,some 5)]),
  (528,64,[(528,some 1),(528,some 3),(528,some 4),(528,some 6),(528,some 8),(528,some 9),(528,some 10),(528,some 14),(576,some 4),(576,some 7),(576,some 9),(576,some 10),(576,some 12),(576,some 13),(576,some 16),(559,some 1),(559,some 2),(559,some 6),(559,some 8),(559,some 11),(559,some 14),(1861,some 7),(1861,some 11),(1861,some 14),(1861,some 15),(544,some 2),(544,some 8),(544,some 11),(544,some 14),(838,some 3),(838,some 5),(841,some 3),(789,some 3),(789,some 6),(789,some 11),(789,some 14),(640,some 11),(640,some 14),(790,some 5),(790,some 6),(790,some 10),(790,some 13),(1814,some 5),(1814,some 6),(1813,some 3),(1813,some 6),(1583,some 6),(902,some 2),(902,some 4),(902,some 5),(1926,some 4),(1926,some 5),(901,some 10),(1772,some 0),(1772,some 6),(748,some 0),(1862,some 5),(1834,some 9),(1834,some 10),(1834,some 12),(1834,some 13),(700,some 0),(1724,some 0)]),
  (533,64,[(533,some 1),(533,some 2),(533,some 3),(533,some 4),(533,some 5),(533,some 6),(533,some 8),(533,some 11),(533,some 12),(533,some 14),(533,some 17),(581,some 2),(581,some 4),(581,some 5),(581,some 7),(581,some 11),(581,some 14),(534,some 3),(534,some 4),(534,some 5),(534,some 6),(534,some 8),(534,some 10),(534,some 13),(554,some 1),(554,some 4),(554,some 8),(554,some 9),(554,some 10),(554,some 12),(554,some 13),(1856,some 1),(1856,some 7),(1856,some 10),(537,some 8),(549,some 4),(549,some 8),(1980,some 0),(956,some 0),(832,some 7),(582,some 5),(582,some 7),(582,some 10),(784,some 3),(784,some 6),(585,some 7),(645,some 9),(645,some 10),(2028,some 0),(2028,some 3),(2028,some 6),(1004,some 0),(553,some 8),(553,some 12),(1558,some 5),(1558,some 6),(538,some 8),(550,some 8),(550,some 11),(550,some 14),(1606,some 10),(1808,some 3),(1808,some 6)]),
  (592,32,[(592,some 3),(592,some 4),(592,some 6),(592,some 7),(592,some 9),(592,some 10),(592,some 11),(592,some 12),(592,some 13),(592,some 14),(592,some 16),(623,some 1),(623,some 2),(623,some 6),(623,some 7),(773,some 17),(608,some 2),(608,some 7),(656,some 2),(774,some 5),(774,some 13),(774,some 14),(777,some 14),(1017,some 0),(1017,some 2),(1017,some 5),(1798,some 5),(2041,some 0),(2041,some 2),(2041,some 5),(671,some 2)]),
  (597,24,[(597,some 2),(597,some 3),(597,some 4),(597,some 5),(597,some 6),(597,some 7),(598,some 3),(598,some 5),(598,some 6),(598,some 7),(598,some 10),(598,some 11),(618,some 1),(618,some 7),(618,some 9),(618,some 10),(618,some 11),(768,some 11),(601,some 7),(601,some 11),(613,some 7),(613,some 11),(614,some 7)]),
  (853,24,[(853,some 2),(853,some 3),(853,some 4),(853,some 5),(853,some 6),(853,some 7),(1878,some 3),(1878,some 5),(1878,some 6),(1878,some 7),(1878,some 10),(1878,some 11),(1898,some 1),(1898,some 7),(1898,some 9),(1898,some 10),(1898,some 11),(1536,some 11),(1881,some 7),(1881,some 11),(1893,some 7),(1893,some 11),(870,some 7)]),
  (1295,1,[]),
  (1331,4,[(1331,some 0),(1331,some 1),(1340,some 1)]),
  (1520,1,[]),
  (1535,1,[]),
  (1621,24,[(1621,some 2),(1621,some 3),(1621,some 4),(1621,some 5),(1621,some 6),(1621,some 7),(1622,some 3),(1622,some 5),(1622,some 6),(1622,some 7),(1622,some 10),(1622,some 11),(1642,some 1),(1642,some 7),(1642,some 9),(1642,some 10),(1642,some 11),(1792,some 11),(1625,some 7),(1625,some 11),(1637,some 7),(1637,some 11),(1638,some 7)])]
def children2_BlueF_4 : List L2NodeL4 := chunkBlueF_8

def words1_BlueF_5 : List (List Nat) := [[0],[1],[2],[3],[8],[9],[4],[5],[6],[10,2,10],[10,13,10],[11,0,11],[11,13,11],[12,13,12],[13,10,13],[13,11,13],[13,12,13],[10,9,3,13],[13,3,9,10]]
def orbits2_BlueF_5 : List (Nat × Nat × List (Nat × Option Nat)) :=
  [(512,24,[(512,some 5),(512,some 10),(512,some 12),(512,some 13),(1877,some 4),(1877,some 7),(1877,some 8),(854,some 4),(854,some 6),(854,some 7),(854,some 8),(854,some 12),(854,some 13),(857,some 8),(857,some 13),(937,some 0),(937,some 3),(937,some 6),(874,some 2),(874,some 10),(874,some 12),(874,some 13),(869,some 13)]),
  (517,192,[(517,some 1),(517,some 3),(517,some 5),(517,some 6),(517,some 14),(517,some 18),(529,some 0),(529,some 2),(529,some 3),(529,some 5),(529,some 7),(529,some 9),(529,some 11),(529,some 12),(529,some 14),(529,some 15),(529,some 18),(518,some 4),(518,some 6),(518,some 12),(518,some 13),(518,some 15),(518,some 16),(1872,some 4),(1872,some 7),(1872,some 8),(1872,some 12),(1872,some 13),(1872,some 16),(521,some 13),(521,some 16),(848,some 4),(848,some 7),(848,some 8),(1556,some 2),(1556,some 5),(1556,some 6),(1556,some 7),(1556,some 9),(1556,some 10),(1556,some 13),(577,some 3),(577,some 4),(577,some 5),(577,some 8),(577,some 12),(577,some 15),(530,some 4),(530,some 7),(530,some 9),(530,some 11),(530,some 13),(530,some 16),(1860,some 2),(1860,some 4),(1860,some 8),(1860,some 11),(1860,some 13),(1860,some 16),(545,some 4),(545,some 9),(545,some 10),(545,some 11),(545,some 13),(545,some 14),(545,some 16),(1601,some 4),(532,some 10),(532,some 13),(836,some 4),(836,some 8),(1542,some 6),(863,some 8),(863,some 13),(863,some 16),(943,some 5),(943,some 17),(1887,some 8),(1785,some 6),(761,some 6),(1604,some 1),(1604,some 4),(1604,some 5),(1604,some 6),(1604,some 8),(1604,some 10),(1604,some 13),(1604,some 14),(1604,some 16),(1604,some 17),(833,some 4),(833,some 8),(1560,some 7),(1560,some 9),(1572,some 9),(1572,some 12),(1572,some 15),(580,some 1),(580,some 4),(1858,some 8),(1858,some 13),(1981,some 0),(1981,some 3),(1981,some 11),(578,some 4),(578,some 8),(578,some 13),(638,some 2),(638,some 8),(638,some 9),(638,some 10),(638,some 13),(788,some 7),(788,some 13),(1816,some 1),(1816,some 7),(1554,some 7),(546,some 9),(546,some 11),(1602,some 4),(1602,some 13),(955,some 0),(955,some 5),(955,some 17),(1812,some 13),(1915,some 2),(1915,some 9),(1915,some 11),(1924,some 11),(1924,some 12),(1924,some 15),(1773,some 0),(1773,some 11),(1665,some 4),(1665,some 10),(904,some 0),(834,some 13),(1616,some 4),(1616,some 5),(1616,some 7),(1616,some 8),(1616,some 10),(1616,some 12),(1616,some 13),(1616,some 14),(1616,some 15),(1616,some 16),(1616,some 17),(1659,some 2),(1659,some 6),(1659,some 8),(1659,some 9),(1659,some 12),(1659,some 15),(1809,some 7),(1608,some 8),(1668,some 12),(1668,some 15),(1810,some 16),(2029,some 0),(2029,some 3),(2029,some 11),(1005,some 3),(785,some 7),(1918,some 2),(1918,some 9),(1918,some 13),(1576,some 9),(584,some 1),(584,some 4),(644,some 1),(592,some 4),(701,some 0),(701,some 11),(894,some 13),(1647,some 2),(1647,some 7),(1647,some 8),(1632,some 8),(1798,some 6),(1798,some 15),(1798,some 16),(1801,some 16),(2041,some 0),(2041,some 3),(2041,some 6),(774,some 6),(1017,some 0),(1017,some 3),(1017,some 6),(623,some 2)]),
  (597,24,[(597,some 3),(597,some 4),(597,some 5),(597,some 6),(597,some 7),(597,some 8),(598,some 4),(598,some 6),(598,some 7),(598,some 8),(598,some 12),(598,some 13),(618,some 2),(618,some 8),(618,some 10),(618,some 12),(618,some 13),(768,some 13),(601,some 8),(601,some 13),(613,some 8),(613,some 13),(614,some 8)]),
  (853,24,[(853,some 3),(853,some 4),(853,some 5),(853,some 6),(853,some 7),(853,some 8),(1878,some 4),(1878,some 6),(1878,some 7),(1878,some 8),(1878,some 12),(1878,some 13),(1898,some 2),(1898,some 8),(1898,some 10),(1898,some 12),(1898,some 13),(1536,some 13),(1881,some 8),(1881,some 13),(1893,some 8),(1893,some 13),(870,some 8)]),
  (1295,6,[(1295,some 1),(1331,some 0),(1331,some 2),(1340,some 2),(1484,some 1)]),
  (1535,1,[]),
  (1621,24,[(1621,some 3),(1621,some 4),(1621,some 5),(1621,some 6),(1621,some 7),(1621,some 8),(1622,some 4),(1622,some 6),(1622,some 7),(1622,some 8),(1622,some 12),(1622,some 13),(1642,some 2),(1642,some 8),(1642,some 10),(1642,some 12),(1642,some 13),(1792,some 13),(1625,some 8),(1625,some 13),(1637,some 8),(1637,some 13),(1638,some 8)])]
def children2_BlueF_5 : List L2NodeL4 := chunkBlueF_9

def targetBlueF : Nat := 0x2d3840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b5dc000000000e196000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002139000000000262500000000002587800000000004ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049368000000002dae60000000007ba98000000000aeba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026250000000003a1d3000000000ce1a8000000001faf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac440000000021ea300000000095808000000003337e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L0_BlueF_ok :
    (0 < 2048 && 256 < 2048 && checkStabN applyBasePrimN 0 256 [] words0_BlueF &&
     checkOrbitTreesN applyBasePrimN words0_BlueF
       (if false then fun u => ((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       (bmAN 0 &&& bmAN 256) orbits1_BlueF &&
     ((orbits1_BlueF.map fun o => (o.1, o.2.1)) == [(512, 48), (513, 256), (517, 192), (853, 48), (1039, 12), (1279, 2)])) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_0_ok :
    (512 < 2048 && checkStabN applyBasePrimN 0 256 [512] words1_BlueF_0 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_0
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (512 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 512) orbits2_BlueF_0 &&
     ((orbits2_BlueF_0.map fun o => (o.1, o.2.1)) == (children2_BlueF_0.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_1_ok :
    (513 < 2048 && checkStabN applyBasePrimN 0 256 [513] words1_BlueF_1 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_1
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (513 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 513) orbits2_BlueF_1 &&
     ((orbits2_BlueF_1.map fun o => (o.1, o.2.1)) == (children2_BlueF_1.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_2_ok :
    (517 < 2048 && checkStabN applyBasePrimN 0 256 [517] words1_BlueF_2 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_2
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (517 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 517) orbits2_BlueF_2 &&
     ((orbits2_BlueF_2.map fun o => (o.1, o.2.1)) == (children2_BlueF_2.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_3_ok :
    (853 < 2048 && checkStabN applyBasePrimN 0 256 [853] words1_BlueF_3 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_3
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (853 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 853) orbits2_BlueF_3 &&
     ((orbits2_BlueF_3.map fun o => (o.1, o.2.1)) == (children2_BlueF_3.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_4_ok :
    (1039 < 2048 && checkStabN applyBasePrimN 0 256 [1039] words1_BlueF_4 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_4
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (1039 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 1039) orbits2_BlueF_4 &&
     ((orbits2_BlueF_4.map fun o => (o.1, o.2.1)) == (children2_BlueF_4.map fun c => (c.r2, c.m2)))) = true := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem check_L1_BlueF_5_ok :
    (1279 < 2048 && checkStabN applyBasePrimN 0 256 [1279] words1_BlueF_5 &&
     checkOrbitTreesN applyBasePrimN words1_BlueF_5
       (if false then fun u => (((((1 <<< cidOfN (0 &&& 1023)) ||| (1 <<< cidOfN (256 &&& 1023))) ||| (1 <<< cidOfN (1279 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
       ((bmAN 0 &&& bmAN 256) &&& bmAN 1279) orbits2_BlueF_5 &&
     ((orbits2_BlueF_5.map fun o => (o.1, o.2.1)) == (children2_BlueF_5.map fun c => (c.r2, c.m2)))) = true := by
  rfl

theorem target_BlueF_eq :
    48 * (targetBlueF_0 + targetBlueF_1) + 256 * (targetBlueF_2 + targetBlueF_3) + 192 * (targetBlueF_4 + targetBlueF_5) + 48 * (targetBlueF_6 + targetBlueF_7) + 12 * (targetBlueF_8) + 2 * (targetBlueF_9) = targetBlueF := by
  rfl

end RamseyK7
