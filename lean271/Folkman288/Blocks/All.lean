import Mathlib.Tactic.IntervalCases
import Folkman288.PSD
import Folkman288.Blocks.Block00
import Folkman288.Blocks.Block01
import Folkman288.Blocks.Block02
import Folkman288.Blocks.Block03
import Folkman288.Blocks.Block04
import Folkman288.Blocks.Block05
import Folkman288.Blocks.Block06
import Folkman288.Blocks.Block07
import Folkman288.Blocks.Block08
import Folkman288.Blocks.Block09
import Folkman288.Blocks.Block10
import Folkman288.Blocks.Block11
import Folkman288.Blocks.Block12
import Folkman288.Blocks.Block13
import Folkman288.Blocks.Block14
import Folkman288.Blocks.Block15

/-! All 256 blocks are positive semidefinite. -/

namespace F288

theorem psd_00 (a : Nat) (h1 : 0 ≤ a) (h2 : a < 16) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 0 cert0 block0_ok
  · exact psd_of_blockOK 1 cert1 block1_ok
  · exact psd_of_blockOK 2 cert2 block2_ok
  · exact psd_of_blockOK 3 cert3 block3_ok
  · exact psd_of_blockOK 4 cert4 block4_ok
  · exact psd_of_blockOK 5 cert5 block5_ok
  · exact psd_of_blockOK 6 cert6 block6_ok
  · exact psd_of_blockOK 7 cert7 block7_ok
  · exact psd_of_blockOK 8 cert8 block8_ok
  · exact psd_of_blockOK 9 cert9 block9_ok
  · exact psd_of_blockOK 10 cert10 block10_ok
  · exact psd_of_blockOK 11 cert11 block11_ok
  · exact psd_of_blockOK 12 cert12 block12_ok
  · exact psd_of_blockOK 13 cert13 block13_ok
  · exact psd_of_blockOK 14 cert14 block14_ok
  · exact psd_of_blockOK 15 cert15 block15_ok

theorem psd_01 (a : Nat) (h1 : 16 ≤ a) (h2 : a < 32) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 16 cert16 block16_ok
  · exact psd_of_blockOK 17 cert17 block17_ok
  · exact psd_of_blockOK 18 cert18 block18_ok
  · exact psd_of_blockOK 19 cert19 block19_ok
  · exact psd_of_blockOK 20 cert20 block20_ok
  · exact psd_of_blockOK 21 cert21 block21_ok
  · exact psd_of_blockOK 22 cert22 block22_ok
  · exact psd_of_blockOK 23 cert23 block23_ok
  · exact psd_of_blockOK 24 cert24 block24_ok
  · exact psd_of_blockOK 25 cert25 block25_ok
  · exact psd_of_blockOK 26 cert26 block26_ok
  · exact psd_of_blockOK 27 cert27 block27_ok
  · exact psd_of_blockOK 28 cert28 block28_ok
  · exact psd_of_blockOK 29 cert29 block29_ok
  · exact psd_of_blockOK 30 cert30 block30_ok
  · exact psd_of_blockOK 31 cert31 block31_ok

theorem psd_02 (a : Nat) (h1 : 32 ≤ a) (h2 : a < 48) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 32 cert32 block32_ok
  · exact psd_of_blockOK 33 cert33 block33_ok
  · exact psd_of_blockOK 34 cert34 block34_ok
  · exact psd_of_blockOK 35 cert35 block35_ok
  · exact psd_of_blockOK 36 cert36 block36_ok
  · exact psd_of_blockOK 37 cert37 block37_ok
  · exact psd_of_blockOK 38 cert38 block38_ok
  · exact psd_of_blockOK 39 cert39 block39_ok
  · exact psd_of_blockOK 40 cert40 block40_ok
  · exact psd_of_blockOK 41 cert41 block41_ok
  · exact psd_of_blockOK 42 cert42 block42_ok
  · exact psd_of_blockOK 43 cert43 block43_ok
  · exact psd_of_blockOK 44 cert44 block44_ok
  · exact psd_of_blockOK 45 cert45 block45_ok
  · exact psd_of_blockOK 46 cert46 block46_ok
  · exact psd_of_blockOK 47 cert47 block47_ok

theorem psd_03 (a : Nat) (h1 : 48 ≤ a) (h2 : a < 64) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 48 cert48 block48_ok
  · exact psd_of_blockOK 49 cert49 block49_ok
  · exact psd_of_blockOK 50 cert50 block50_ok
  · exact psd_of_blockOK 51 cert51 block51_ok
  · exact psd_of_blockOK 52 cert52 block52_ok
  · exact psd_of_blockOK 53 cert53 block53_ok
  · exact psd_of_blockOK 54 cert54 block54_ok
  · exact psd_of_blockOK 55 cert55 block55_ok
  · exact psd_of_blockOK 56 cert56 block56_ok
  · exact psd_of_blockOK 57 cert57 block57_ok
  · exact psd_of_blockOK 58 cert58 block58_ok
  · exact psd_of_blockOK 59 cert59 block59_ok
  · exact psd_of_blockOK 60 cert60 block60_ok
  · exact psd_of_blockOK 61 cert61 block61_ok
  · exact psd_of_blockOK 62 cert62 block62_ok
  · exact psd_of_blockOK 63 cert63 block63_ok

theorem psd_04 (a : Nat) (h1 : 64 ≤ a) (h2 : a < 80) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 64 cert64 block64_ok
  · exact psd_of_blockOK 65 cert65 block65_ok
  · exact psd_of_blockOK 66 cert66 block66_ok
  · exact psd_of_blockOK 67 cert67 block67_ok
  · exact psd_of_blockOK 68 cert68 block68_ok
  · exact psd_of_blockOK 69 cert69 block69_ok
  · exact psd_of_blockOK 70 cert70 block70_ok
  · exact psd_of_blockOK 71 cert71 block71_ok
  · exact psd_of_blockOK 72 cert72 block72_ok
  · exact psd_of_blockOK 73 cert73 block73_ok
  · exact psd_of_blockOK 74 cert74 block74_ok
  · exact psd_of_blockOK 75 cert75 block75_ok
  · exact psd_of_blockOK 76 cert76 block76_ok
  · exact psd_of_blockOK 77 cert77 block77_ok
  · exact psd_of_blockOK 78 cert78 block78_ok
  · exact psd_of_blockOK 79 cert79 block79_ok

theorem psd_05 (a : Nat) (h1 : 80 ≤ a) (h2 : a < 96) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 80 cert80 block80_ok
  · exact psd_of_blockOK 81 cert81 block81_ok
  · exact psd_of_blockOK 82 cert82 block82_ok
  · exact psd_of_blockOK 83 cert83 block83_ok
  · exact psd_of_blockOK 84 cert84 block84_ok
  · exact psd_of_blockOK 85 cert85 block85_ok
  · exact psd_of_blockOK 86 cert86 block86_ok
  · exact psd_of_blockOK 87 cert87 block87_ok
  · exact psd_of_blockOK 88 cert88 block88_ok
  · exact psd_of_blockOK 89 cert89 block89_ok
  · exact psd_of_blockOK 90 cert90 block90_ok
  · exact psd_of_blockOK 91 cert91 block91_ok
  · exact psd_of_blockOK 92 cert92 block92_ok
  · exact psd_of_blockOK 93 cert93 block93_ok
  · exact psd_of_blockOK 94 cert94 block94_ok
  · exact psd_of_blockOK 95 cert95 block95_ok

theorem psd_06 (a : Nat) (h1 : 96 ≤ a) (h2 : a < 112) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 96 cert96 block96_ok
  · exact psd_of_blockOK 97 cert97 block97_ok
  · exact psd_of_blockOK 98 cert98 block98_ok
  · exact psd_of_blockOK 99 cert99 block99_ok
  · exact psd_of_blockOK 100 cert100 block100_ok
  · exact psd_of_blockOK 101 cert101 block101_ok
  · exact psd_of_blockOK 102 cert102 block102_ok
  · exact psd_of_blockOK 103 cert103 block103_ok
  · exact psd_of_blockOK 104 cert104 block104_ok
  · exact psd_of_blockOK 105 cert105 block105_ok
  · exact psd_of_blockOK 106 cert106 block106_ok
  · exact psd_of_blockOK 107 cert107 block107_ok
  · exact psd_of_blockOK 108 cert108 block108_ok
  · exact psd_of_blockOK 109 cert109 block109_ok
  · exact psd_of_blockOK 110 cert110 block110_ok
  · exact psd_of_blockOK 111 cert111 block111_ok

theorem psd_07 (a : Nat) (h1 : 112 ≤ a) (h2 : a < 128) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 112 cert112 block112_ok
  · exact psd_of_blockOK 113 cert113 block113_ok
  · exact psd_of_blockOK 114 cert114 block114_ok
  · exact psd_of_blockOK 115 cert115 block115_ok
  · exact psd_of_blockOK 116 cert116 block116_ok
  · exact psd_of_blockOK 117 cert117 block117_ok
  · exact psd_of_blockOK 118 cert118 block118_ok
  · exact psd_of_blockOK 119 cert119 block119_ok
  · exact psd_of_blockOK 120 cert120 block120_ok
  · exact psd_of_blockOK 121 cert121 block121_ok
  · exact psd_of_blockOK 122 cert122 block122_ok
  · exact psd_of_blockOK 123 cert123 block123_ok
  · exact psd_of_blockOK 124 cert124 block124_ok
  · exact psd_of_blockOK 125 cert125 block125_ok
  · exact psd_of_blockOK 126 cert126 block126_ok
  · exact psd_of_blockOK 127 cert127 block127_ok

theorem psd_08 (a : Nat) (h1 : 128 ≤ a) (h2 : a < 144) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 128 cert128 block128_ok
  · exact psd_of_blockOK 129 cert129 block129_ok
  · exact psd_of_blockOK 130 cert130 block130_ok
  · exact psd_of_blockOK 131 cert131 block131_ok
  · exact psd_of_blockOK 132 cert132 block132_ok
  · exact psd_of_blockOK 133 cert133 block133_ok
  · exact psd_of_blockOK 134 cert134 block134_ok
  · exact psd_of_blockOK 135 cert135 block135_ok
  · exact psd_of_blockOK 136 cert136 block136_ok
  · exact psd_of_blockOK 137 cert137 block137_ok
  · exact psd_of_blockOK 138 cert138 block138_ok
  · exact psd_of_blockOK 139 cert139 block139_ok
  · exact psd_of_blockOK 140 cert140 block140_ok
  · exact psd_of_blockOK 141 cert141 block141_ok
  · exact psd_of_blockOK 142 cert142 block142_ok
  · exact psd_of_blockOK 143 cert143 block143_ok

theorem psd_09 (a : Nat) (h1 : 144 ≤ a) (h2 : a < 160) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 144 cert144 block144_ok
  · exact psd_of_blockOK 145 cert145 block145_ok
  · exact psd_of_blockOK 146 cert146 block146_ok
  · exact psd_of_blockOK 147 cert147 block147_ok
  · exact psd_of_blockOK 148 cert148 block148_ok
  · exact psd_of_blockOK 149 cert149 block149_ok
  · exact psd_of_blockOK 150 cert150 block150_ok
  · exact psd_of_blockOK 151 cert151 block151_ok
  · exact psd_of_blockOK 152 cert152 block152_ok
  · exact psd_of_blockOK 153 cert153 block153_ok
  · exact psd_of_blockOK 154 cert154 block154_ok
  · exact psd_of_blockOK 155 cert155 block155_ok
  · exact psd_of_blockOK 156 cert156 block156_ok
  · exact psd_of_blockOK 157 cert157 block157_ok
  · exact psd_of_blockOK 158 cert158 block158_ok
  · exact psd_of_blockOK 159 cert159 block159_ok

theorem psd_10 (a : Nat) (h1 : 160 ≤ a) (h2 : a < 176) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 160 cert160 block160_ok
  · exact psd_of_blockOK 161 cert161 block161_ok
  · exact psd_of_blockOK 162 cert162 block162_ok
  · exact psd_of_blockOK 163 cert163 block163_ok
  · exact psd_of_blockOK 164 cert164 block164_ok
  · exact psd_of_blockOK 165 cert165 block165_ok
  · exact psd_of_blockOK 166 cert166 block166_ok
  · exact psd_of_blockOK 167 cert167 block167_ok
  · exact psd_of_blockOK 168 cert168 block168_ok
  · exact psd_of_blockOK 169 cert169 block169_ok
  · exact psd_of_blockOK 170 cert170 block170_ok
  · exact psd_of_blockOK 171 cert171 block171_ok
  · exact psd_of_blockOK 172 cert172 block172_ok
  · exact psd_of_blockOK 173 cert173 block173_ok
  · exact psd_of_blockOK 174 cert174 block174_ok
  · exact psd_of_blockOK 175 cert175 block175_ok

theorem psd_11 (a : Nat) (h1 : 176 ≤ a) (h2 : a < 192) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 176 cert176 block176_ok
  · exact psd_of_blockOK 177 cert177 block177_ok
  · exact psd_of_blockOK 178 cert178 block178_ok
  · exact psd_of_blockOK 179 cert179 block179_ok
  · exact psd_of_blockOK 180 cert180 block180_ok
  · exact psd_of_blockOK 181 cert181 block181_ok
  · exact psd_of_blockOK 182 cert182 block182_ok
  · exact psd_of_blockOK 183 cert183 block183_ok
  · exact psd_of_blockOK 184 cert184 block184_ok
  · exact psd_of_blockOK 185 cert185 block185_ok
  · exact psd_of_blockOK 186 cert186 block186_ok
  · exact psd_of_blockOK 187 cert187 block187_ok
  · exact psd_of_blockOK 188 cert188 block188_ok
  · exact psd_of_blockOK 189 cert189 block189_ok
  · exact psd_of_blockOK 190 cert190 block190_ok
  · exact psd_of_blockOK 191 cert191 block191_ok

theorem psd_12 (a : Nat) (h1 : 192 ≤ a) (h2 : a < 208) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 192 cert192 block192_ok
  · exact psd_of_blockOK 193 cert193 block193_ok
  · exact psd_of_blockOK 194 cert194 block194_ok
  · exact psd_of_blockOK 195 cert195 block195_ok
  · exact psd_of_blockOK 196 cert196 block196_ok
  · exact psd_of_blockOK 197 cert197 block197_ok
  · exact psd_of_blockOK 198 cert198 block198_ok
  · exact psd_of_blockOK 199 cert199 block199_ok
  · exact psd_of_blockOK 200 cert200 block200_ok
  · exact psd_of_blockOK 201 cert201 block201_ok
  · exact psd_of_blockOK 202 cert202 block202_ok
  · exact psd_of_blockOK 203 cert203 block203_ok
  · exact psd_of_blockOK 204 cert204 block204_ok
  · exact psd_of_blockOK 205 cert205 block205_ok
  · exact psd_of_blockOK 206 cert206 block206_ok
  · exact psd_of_blockOK 207 cert207 block207_ok

theorem psd_13 (a : Nat) (h1 : 208 ≤ a) (h2 : a < 224) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 208 cert208 block208_ok
  · exact psd_of_blockOK 209 cert209 block209_ok
  · exact psd_of_blockOK 210 cert210 block210_ok
  · exact psd_of_blockOK 211 cert211 block211_ok
  · exact psd_of_blockOK 212 cert212 block212_ok
  · exact psd_of_blockOK 213 cert213 block213_ok
  · exact psd_of_blockOK 214 cert214 block214_ok
  · exact psd_of_blockOK 215 cert215 block215_ok
  · exact psd_of_blockOK 216 cert216 block216_ok
  · exact psd_of_blockOK 217 cert217 block217_ok
  · exact psd_of_blockOK 218 cert218 block218_ok
  · exact psd_of_blockOK 219 cert219 block219_ok
  · exact psd_of_blockOK 220 cert220 block220_ok
  · exact psd_of_blockOK 221 cert221 block221_ok
  · exact psd_of_blockOK 222 cert222 block222_ok
  · exact psd_of_blockOK 223 cert223 block223_ok

theorem psd_14 (a : Nat) (h1 : 224 ≤ a) (h2 : a < 240) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 224 cert224 block224_ok
  · exact psd_of_blockOK 225 cert225 block225_ok
  · exact psd_of_blockOK 226 cert226 block226_ok
  · exact psd_of_blockOK 227 cert227 block227_ok
  · exact psd_of_blockOK 228 cert228 block228_ok
  · exact psd_of_blockOK 229 cert229 block229_ok
  · exact psd_of_blockOK 230 cert230 block230_ok
  · exact psd_of_blockOK 231 cert231 block231_ok
  · exact psd_of_blockOK 232 cert232 block232_ok
  · exact psd_of_blockOK 233 cert233 block233_ok
  · exact psd_of_blockOK 234 cert234 block234_ok
  · exact psd_of_blockOK 235 cert235 block235_ok
  · exact psd_of_blockOK 236 cert236 block236_ok
  · exact psd_of_blockOK 237 cert237 block237_ok
  · exact psd_of_blockOK 238 cert238 block238_ok
  · exact psd_of_blockOK 239 cert239 block239_ok

theorem psd_15 (a : Nat) (h1 : 240 ≤ a) (h2 : a < 256) : PSDBlock a := by
  interval_cases a
  · exact psd_of_blockOK 240 cert240 block240_ok
  · exact psd_of_blockOK 241 cert241 block241_ok
  · exact psd_of_blockOK 242 cert242 block242_ok
  · exact psd_of_blockOK 243 cert243 block243_ok
  · exact psd_of_blockOK 244 cert244 block244_ok
  · exact psd_of_blockOK 245 cert245 block245_ok
  · exact psd_of_blockOK 246 cert246 block246_ok
  · exact psd_of_blockOK 247 cert247 block247_ok
  · exact psd_of_blockOK 248 cert248 block248_ok
  · exact psd_of_blockOK 249 cert249 block249_ok
  · exact psd_of_blockOK 250 cert250 block250_ok
  · exact psd_of_blockOK 251 cert251 block251_ok
  · exact psd_of_blockOK 252 cert252 block252_ok
  · exact psd_of_blockOK 253 cert253 block253_ok
  · exact psd_of_blockOK 254 cert254 block254_ok
  · exact psd_of_blockOK 255 cert255 block255_ok

theorem allPSD : ∀ a < 256, PSDBlock a := by
  intro a ha
  rcases Nat.lt_or_ge a 16 with h0 | h0
  · exact psd_00 a (by omega) h0
  rcases Nat.lt_or_ge a 32 with h1 | h1
  · exact psd_01 a (by omega) h1
  rcases Nat.lt_or_ge a 48 with h2 | h2
  · exact psd_02 a (by omega) h2
  rcases Nat.lt_or_ge a 64 with h3 | h3
  · exact psd_03 a (by omega) h3
  rcases Nat.lt_or_ge a 80 with h4 | h4
  · exact psd_04 a (by omega) h4
  rcases Nat.lt_or_ge a 96 with h5 | h5
  · exact psd_05 a (by omega) h5
  rcases Nat.lt_or_ge a 112 with h6 | h6
  · exact psd_06 a (by omega) h6
  rcases Nat.lt_or_ge a 128 with h7 | h7
  · exact psd_07 a (by omega) h7
  rcases Nat.lt_or_ge a 144 with h8 | h8
  · exact psd_08 a (by omega) h8
  rcases Nat.lt_or_ge a 160 with h9 | h9
  · exact psd_09 a (by omega) h9
  rcases Nat.lt_or_ge a 176 with h10 | h10
  · exact psd_10 a (by omega) h10
  rcases Nat.lt_or_ge a 192 with h11 | h11
  · exact psd_11 a (by omega) h11
  rcases Nat.lt_or_ge a 208 with h12 | h12
  · exact psd_12 a (by omega) h12
  rcases Nat.lt_or_ge a 224 with h13 | h13
  · exact psd_13 a (by omega) h13
  rcases Nat.lt_or_ge a 240 with h14 | h14
  · exact psd_14 a (by omega) h14
  exact psd_15 a (by omega) ha

end F288
