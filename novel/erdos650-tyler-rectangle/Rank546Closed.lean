import Rank546Shard0Replay
import Rank546Shard1Replay
import Rank546Shard2Replay
import Rank546Shard3Replay
import Rank546Shard4Replay
import Rank546Shard5Replay
import Rank546Shard6Replay
import Rank546Shard7Replay
import Rank546Shard8Replay
import Rank546Shard9Replay
import Rank546Shard10Replay

namespace Tyler650.Rank546Coverage
open Finset

theorem coverage_closed : CoverageClosed := by
  apply coverage_from_third
  intro i
  fin_cases i
  · exact t000
  · exact t001
  · exact t002
  · exact t003
  · exact t004
  · exact t005
  · exact t006
  · exact t007
  · exact t008
  · exact t009
  · exact t010
  · exact t011
  · exact t012
  · exact t013
  · exact t014
  · exact t015
  · exact t016
  · exact t017
  · exact t018
  · exact t019
  · exact t020
  · exact t021
  · exact t022
  · exact t023
  · exact t024
  · exact t025
  · exact t026
  · exact t027
  · exact t028
  · exact t029
  · exact t030
  · exact t031
  · exact t032
  · exact t033
  · exact t034
  · exact t035
  · exact t036
  · exact t037
  · exact t038
  · exact t039
  · exact t040
  · exact t041
  · exact t042
  · exact t043
  · exact t044
  · exact t045
  · exact t046
  · exact t047
  · exact t048
  · exact t049
  · exact t050
  · exact t051
  · exact t052
  · exact t053
  · exact t054
  · exact t055
  · exact t056
  · exact t057
  · exact t058
  · exact t059
  · exact t060
  · exact t061
  · exact t062
  · exact t063
  · exact t064
  · exact t065
  · exact t066
  · exact t067
  · exact t068
  · exact t069
  · exact t070
  · exact t071
  · exact t072
  · exact t073
  · exact t074
  · exact t075
  · exact t076
  · exact t077
  · exact t078
  · exact t079
  · exact t080
  · exact t081
  · exact t082
  · exact t083
  · exact t084
  · exact t085
  · exact t086
  · exact t087
  · exact t088
  · exact t089
  · exact t090
  · exact t091
  · exact t092
  · exact t093
  · exact t094
  · exact t095
  · exact t096
  · exact t097
  · exact t098
  · exact t099
  · exact t100
  · exact t101
  · exact t102
  · exact t103
  · exact t104
  · exact t105
  · exact t106
  · exact t107
  · exact t108
  · exact t109
  · exact t110
  · exact t111
  · exact t112
  · exact t113
  · exact t114
  · exact t115
  · exact t116
  · exact t117
  · exact t118
  · exact t119
  · exact t120
  · exact t121
  · exact t122
  · exact t123
  · exact t124
  · exact t125
  · exact t126
  · exact t127
  · exact t128
  · exact t129
  · exact t130
  · exact t131
  · exact t132
  · exact t133
  · exact t134
  · exact t135
  · exact t136
  · exact t137
  · exact t138
  · exact t139
  · exact t140
  · exact t141
  · exact t142
  · exact t143
  · exact t144
  · exact t145
  · exact t146
  · exact t147
  · exact t148
  · exact t149
  · exact t150
  · exact t151
  · exact t152
  · exact t153
  · exact t154
  · exact t155
  · exact t156
  · exact t157
  · exact t158
  · exact t159
  · exact t160
  · exact t161
  · exact t162
  · exact t163
  · exact t164
  · exact t165
  · exact t166
  · exact t167
  · exact t168
  · exact t169
  · exact t170
  · exact t171
  · exact t172
  · exact t173
  · exact t174
  · exact t175
  · exact t176
  · exact t177
  · exact t178
  · exact t179
  · exact t180
  · exact t181
  · exact t182
  · exact t183
  · exact t184
  · exact t185
  · exact t186
  · exact t187
  · exact t188
  · exact t189
  · exact t190
  · exact t191
  · exact t192
  · exact t193
  · exact t194
  · exact t195
  · exact t196
  · exact t197
  · exact t198
  · exact t199
  · exact t200
  · exact t201
  · exact t202
  · exact t203
  · exact t204
  · exact t205
  · exact t206
  · exact t207
  · exact t208
  · exact t209
  · exact t210
  · exact t211
  · exact t212
  · exact t213
  · exact t214
  · exact t215
  · exact t216
  · exact t217
  · exact t218
  · exact t219
  · exact t220
  · exact t221
  · exact t222
  · exact t223
  · exact t224
  · exact t225
  · exact t226
  · exact t227
  · exact t228
  · exact t229
  · exact t230
  · exact t231
  · exact t232
  · exact t233
  · exact t234
  · exact t235
  · exact t236
  · exact t237
  · exact t238
  · exact t239
  · exact t240
  · exact t241
  · exact t242
  · exact t243
  · exact t244
  · exact t245
  · exact t246
  · exact t247
  · exact t248
  · exact t249
  · exact t250
  · exact t251
  · exact t252
  · exact t253

theorem normalized_546_no_double_closed (H : Finset ℕ) (f : ℕ→ℕ) (z : ℕ→ℤ)
    {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hH : H⊆range 20) (hCard : H.card=5)
    (hole : ∀ p < 20, p∈H → f p=6)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q)
    (hAP : ∀ p < 20, f p < 6 →
      z (4-p/4)-2*z (5+p%4)+z (9+f p)=0)
    (ordered : ∀ i < 14, z i < z (i+1))
    (hMark : ∀ i < 15, ∀ j < 15, z i=z j → i=j)
    (hStep : ∀ p < 20, ∀ q < 20, f p < 6 → f q < 6 →
      z (5+p%4)-z (4-p/4)=z (5+q%4)-z (4-q/4) → p=q)
    (hSteps : ∀ p < 20, f p < 6 → z (5+p%4)-z (4-p/4) ≤ (N:ℤ))
    (hMin : ∀ y∈Tyler650.WindowSymmetry.pool S k (Tyler650.WindowSymmetry.phaseLength N t), z 0 ≤ y)
    (hMax : ∀ y∈Tyler650.WindowSymmetry.pool S k (Tyler650.WindowSymmetry.phaseLength N t), y ≤ z 14)
    (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hDouble : ∃ a∈Tyler650.WindowSymmetry.row d k (Tyler650.WindowSymmetry.phaseLength N t),
      ∃ b∈Tyler650.WindowSymmetry.row d k (Tyler650.WindowSymmetry.phaseLength N t),
       a < b ∧ z 5 ≤ a ∧ b ≤ z 8) : False := normalized_546_no_double coverage_closed H f z hH hCard hole rangeF mono hAP ordered hMark hStep hSteps hMin hMax hd dp du hDouble

#print axioms coverage_closed
#print axioms normalized_546_no_double_closed
end Tyler650.Rank546Coverage
